#lang typed/racket

;; Pure Aspergillus rule engine for `#lang typed/racket` source files.
;; Uses Racket's native `read-syntax` source-annotated syntax objects plus
;; line-level checks. Zero IO — takes `(rel-path source-text is-core? is-boundary?)`.

(provide analyze-racket-source)

(require "findings.rkt")

(define MAX-FUNCTION-LINES : Positive-Integer 60)

(define IMPURE-TOKENS : (Listof String)
  '("racket/system" "racket/tcp" "net/url" "file->lines" "file->string"
    "display-to-file" "(random" "current-seconds" "current-milliseconds"
    "system*" "open-input-file" "open-output-file" "delete-directory/files"))

(define MUTATION-TOKENS : (Listof String)
  '("#:mutable" "(set!" "(box " "(make-hash" "(vector-set!"))

;; ─── Safe syntax reader (pure over string port) ──────────────────────────────
(: read-top-forms (-> String String (Listof (Syntaxof Any))))
(define (read-top-forms rel-path src)
  (let* ([lines (string-split src "\n")]
         [body (if (and (not (null? lines))
                        (string-prefix? (string-trim (first lines)) "#lang"))
                   (string-append "\n" (string-join (rest lines) "\n"))
                   src)]
         [inp (open-input-string body)])
    (port-count-lines! inp)
    (let loop : (Listof (Syntaxof Any)) ([acc : (Listof (Syntaxof Any)) '()])
      (let ([stx (with-handlers ([exn:fail:read? (lambda (_e) eof)])
                   (read-syntax rel-path inp))])
        (if (eof-object? stx)
            (reverse acc)
            (loop (cons stx acc)))))))

(: stx-start-line (-> (Syntaxof Any) Positive-Integer))
(define (stx-start-line stx)
  (let ([ln (syntax-line stx)])
    (if (and ln (> ln 0)) ln 1)))

(: stx-line-count (-> (Syntaxof Any) String Positive-Integer))
(define (stx-line-count stx src)
  (let ([pos (syntax-position stx)]
        [sp (syntax-span stx)])
    (if (and pos sp (> pos 0) (> sp 0))
        (let* ([start-idx (min (string-length src) (- pos 1))]
               [end-idx (min (string-length src) (+ start-idx sp))]
               [slice (substring src start-idx end-idx)]
               [n (+ 1 (length (regexp-match* #px"\n" slice)))])
          (if (> n 0) n 1))
        1)))

;; ─── Recursive syntax tree helpers ───────────────────────────────────────────
(: count-occurrences (-> Any (Listof Symbol) Natural))
(define (count-occurrences datum syms)
  (cond
    [(and (pair? datum) (eq? (car datum) 'quote)) 0]
    [(pair? datum)
     (+ (if (and (symbol? (car datum)) (memq (car datum) syms)) 1 0)
        (count-occurrences (car datum) syms)
        (count-occurrences (cdr datum) syms))]
    [else 0]))

(: has-any-symbol? (-> Any (Listof Symbol) Boolean))
(define (has-any-symbol? datum syms)
  (> (count-occurrences datum syms) 0))

(: extract-defined-fn (-> (Syntaxof Any) (U (Pair Symbol (Listof Any)) #f)))
(define (extract-defined-fn stx)
  (let ([d (syntax->datum stx)])
    (match d
      [(list 'define (cons (? symbol? name) _args) body ...) (cons name body)]
      [_ #f])))

;; ─── Rule checks over top-level syntax forms ─────────────────────────────────
(: check-form-asp201 (-> String String (Syntaxof Any) (Listof AspFinding)))
(define (check-form-asp201 rel-path src stx)
  (let ([fn (extract-defined-fn stx)])
    (if fn
        (let ([nlines (stx-line-count stx src)])
          (if (> nlines MAX-FUNCTION-LINES)
              (list (AspFinding rel-path (stx-start-line stx) "ASP201"
                                (format "function `~a` has ~a lines (max ~a)"
                                        (car fn) nlines MAX-FUNCTION-LINES)
                                #t))
              '()))
        '())))

(: check-form-asp202-and-206 (-> String String Boolean (Syntaxof Any) (Listof AspFinding)))
(define (check-form-asp202-and-206 rel-path src is-core? stx)
  (let ([fn (extract-defined-fn stx)])
    (if (or is-core? (not fn))
        '()
        (let* ([name (car fn)]
               [body (cdr fn)]
               [nlines (stx-line-count stx src)]
               [io-hits (count-occurrences
                         body
                         '(system* file->lines file->string display-to-file
                           open-input-file open-output-file delete-directory/files))]
               [logic-hits (count-occurrences body '(if cond match))]
               [guard-hits (count-occurrences body '(if cond match error Finding assert))]
               [asp202 (if (and (> io-hits 0) (> nlines 5) (< guard-hits 2))
                           (list (AspFinding rel-path (stx-start-line stx) "ASP202"
                                             (format "shell IO function `~a` has <2 guards/checks" name)
                                             #t))
                           '())]
               [asp206 (if (and (> io-hits 0) (> logic-hits 3))
                           (list (AspFinding rel-path (stx-start-line stx) "ASP206"
                                             (format "shell function `~a` mixes IO with ~a logic branches"
                                                     name logic-hits)
                                             #t))
                           '())])
          (append asp202 asp206)))))

(: check-form-asp301 (-> String Boolean (Syntaxof Any) (Listof AspFinding)))
(define (check-form-asp301 rel-path is-core? stx)
  (let ([fn (extract-defined-fn stx)])
    (if (and is-core? fn (not (string-suffix? rel-path "totality.rkt")))
        (if (has-any-symbol? (cdr fn) '(error raise))
            (list (AspFinding rel-path (stx-start-line stx) "ASP301"
                              (format "core function `~a` raises/errors instead of returning union result"
                                      (car fn))
                              #t))
            '())
        '())))

(: check-form-asp303-304 (-> String (Syntaxof Any) (Listof AspFinding)))
(define (check-form-asp303-304 rel-path stx)
  (let ([ln (stx-start-line stx)])
    (let loop : (Listof AspFinding) ([d : Any (syntax->datum stx)])
      (match d
        [(list 'with-handlers (list (list _pred (list 'lambda (list param) handler-body)) ...) _expr ...)
         (append
          (if (ormap (lambda ([p : Any])
                       (and (symbol? p) (string-prefix? (symbol->string p) "_")))
                     param)
              (list (AspFinding rel-path ln "ASP304"
                                "with-handlers discards caught exception evidence" #t))
              '())
          (if (ormap (lambda ([hb : Any])
                       (or (equal? hb #f) (equal? hb "") (equal? hb '(quote ()))))
                     handler-body)
              (list (AspFinding rel-path ln "ASP303"
                                "with-handlers swallows error into empty/false sentinel" #t))
              '()))]
        [(cons a b) (append (loop a) (loop b))]
        [_ '()]))))

(: check-form-asp401-404 (-> String (Syntaxof Any) (Listof AspFinding)))
(define (check-form-asp401-404 rel-path stx)
  (let ([ln (stx-start-line stx)])
    (let loop : (Listof AspFinding) ([d : Any (syntax->datum stx)])
      (match d
        [(list 'map _g (list 'map _f _xs))
         (list (AspFinding rel-path ln "ASP401" "fusable nested (map g (map f xs))" #f))]
        [(list 'filter _q (list 'filter _p _xs))
         (list (AspFinding rel-path ln "ASP402" "fusable nested (filter q (filter p xs))" #f))]
        [(list 'lambda (list (? symbol? x)) (list (? symbol? _f) (? symbol? y)))
         (if (eq? x y)
             (list (AspFinding rel-path ln "ASP403" "eta-reducible (lambda (x) (f x))" #f))
             '())]
        [(list 'if _c #t #f)
         (list (AspFinding rel-path ln "ASP404" "redundant conditional boolean (if c #t #f)" #f))]
        [(cons a b) (append (loop a) (loop b))]
        [_ '()]))))

(: check-form-asp411 (-> String (Syntaxof Any) (Listof AspFinding)))
(define (check-form-asp411 rel-path stx)
  (let ([ln (stx-start-line stx)])
    (let loop : (Listof AspFinding) ([d : Any (syntax->datum stx)])
      (match d
        [(list 'cond clauses ...)
         (let* ([bodies (for/list : (Listof Any)
                          ([cl (in-list clauses)]
                           #:when (and (list? cl) (>= (length cl) 2)
                                       (not (eq? (first cl) 'else))
                                       (list? (second cl))))
                          (cdr cl))]
                [dup? (> (length bodies) (length (remove-duplicates bodies)))])
           (append
            (if dup?
                (list (AspFinding rel-path ln "ASP411"
                                  "redundant identical branch bodies in cond" #f))
                '())
            (apply append (map loop clauses))))]
        [(cons a b) (append (loop a) (loop b))]
        [_ '()]))))

;; ─── Line-level structural & core-purity checks ──────────────────────────────
(: check-lines (-> String String Boolean Boolean (Listof AspFinding)))
(define (check-lines rel-path src is-core? is-boundary?)
  (let* ([lines (string-split src "\n")]
         [first-ln (if (null? lines) "" (string-trim (first lines)))]
         [lang-err (if (and is-core? (not (string=? first-ln "#lang typed/racket")))
                       (list (AspFinding rel-path 1 "ASP101"
                                         "core file must start with `#lang typed/racket`" #t))
                       '())])
    (append
     lang-err
     (for/fold ([acc : (Listof AspFinding) '()])
               ([ln (in-list lines)]
                [i (in-naturals 1)])
       (let ([trimmed (string-trim ln)]
             [line-no (if (> i 0) i 1)])
         (if (string-prefix? trimmed ";")
             acc
             (append
              (if (and is-core? (string-contains? ln "require/typed"))
                  (list (AspFinding rel-path line-no "ASP101"
                                    "`require/typed` untyped boundary forbidden in core" #t))
                  '())
              (if is-core?
                  (for/list : (Listof AspFinding)
                    ([tok (in-list MUTATION-TOKENS)]
                     #:when (string-contains? ln tok))
                    (AspFinding rel-path line-no "ASP203"
                                (format "mutable state `~a` forbidden in core" tok) #t))
                  '())
              (if is-core?
                  (for/list : (Listof AspFinding)
                    ([tok (in-list IMPURE-TOKENS)]
                     #:when (string-contains? ln tok))
                    (AspFinding rel-path line-no "ASP205"
                                (format "impure IO/effect `~a` forbidden in core" tok) #t))
                  '())
              (if (and is-core? (not is-boundary?) (regexp-match? #px"\\bAny\\b" ln))
                  (list (AspFinding rel-path line-no "ASP416"
                                    "untyped `Any` forbidden in core outside boundary_parse_paths" #t))
                  '())
              (if (and is-core?
                       (regexp-match? #px"^\\(:\\s+.*\\(U\\s+[^)]*#f\\)\\)+\\s*$" trimmed))
                  (list (AspFinding rel-path line-no "ASP302"
                                    "optional `(U T #f)` return forbidden in core; use named absence" #f))
                  '())
              acc)))))))

;; ─── Public entrypoint ───────────────────────────────────────────────────────
(: analyze-racket-source (-> String String Boolean Boolean (Listof AspFinding)))
(define (analyze-racket-source rel-path src is-core? is-boundary?)
  (let* ([forms (read-top-forms rel-path src)]
         [line-fs (check-lines rel-path src is-core? is-boundary?)]
         [form-fs (for/fold ([acc : (Listof AspFinding) '()])
                            ([stx (in-list forms)])
                    (append
                     (check-form-asp201 rel-path src stx)
                     (check-form-asp202-and-206 rel-path src is-core? stx)
                     (check-form-asp301 rel-path is-core? stx)
                     (check-form-asp303-304 rel-path stx)
                     (check-form-asp401-404 rel-path stx)
                     (check-form-asp411 rel-path stx)
                     acc))])
    (append line-fs form-fs)))
