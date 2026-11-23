#lang typed/racket

;; Fail-closed test suite for `aspergillus/racket`.
;; Exercises positive findings AND clean controls for every implemented rule.

(require "../src/findings.rkt"
         "../src/core_declaration.rkt"
         "../src/rules.rkt"
         "../src/gate.rkt")

(: has-rule? (-> (Listof AspFinding) String Boolean))
(define (has-rule? fs id)
  (ormap (lambda ([f : AspFinding]) (string=? (AspFinding-rule-id f) id)) fs))

(: check-true (-> String Boolean Void))
(define (check-true label cond-val)
  (unless cond-val
    (error 'test-racket-gate "FAILED: ~a" label)))

(define (run-tests) : Void
  ;; Core declaration parsing
  (let ([decl (parse-aspergillus-toml
               "core_paths = [\"core/**\"]\nboundary_parse_paths = [\"core/parse.rkt\"]\n")])
    (check-true "parse-aspergillus-toml succeeds" (CoreDecl? decl))
    (when (CoreDecl? decl)
      (check-true "core/a.rkt in core" (path-in-core? decl "core/a.rkt"))
      (check-true "shell/a.rkt not in core" (not (path-in-core? decl "shell/a.rkt")))
      (check-true "core/parse.rkt is boundary" (path-is-boundary-parse? decl "core/parse.rkt"))))
  (check-true "missing core_paths refused" (string? (parse-aspergillus-toml "# empty\n")))

  ;; Clean core control -> zero findings
  (let ([clean "#lang typed/racket\n(: add1-safe (-> Integer Integer))\n(define (add1-safe x) (+ x 1))\n"])
    (check-true "clean core has zero findings"
                (null? (analyze-racket-source "core/clean.rkt" clean #t #f))))

  ;; ASP101: untyped core & require/typed
  (check-true "ASP101 catches #lang racket in core"
              (has-rule? (analyze-racket-source "core/bad.rkt" "#lang racket\n(define x 1)\n" #t #f)
                         "ASP101"))
  (check-true "ASP101 catches require/typed in core"
              (has-rule? (analyze-racket-source "core/bad.rkt"
                                                "#lang typed/racket\n(require/typed x [y Integer])\n" #t #f)
                         "ASP101"))

  ;; ASP201: function > 60 lines
  (let* ([body-lines (string-join (make-list 62 "  (+ x 1)") "\n")]
         [long-src (format "#lang typed/racket\n(: f (-> Integer Integer))\n(define (f x)\n~a)\n" body-lines)])
    (check-true "ASP201 catches >60-line function"
                (has-rule? (analyze-racket-source "core/long.rkt" long-src #t #f) "ASP201")))

  ;; ASP203: mutable state in core
  (check-true "ASP203 catches #:mutable in core"
              (has-rule? (analyze-racket-source "core/mut.rkt"
                                                "#lang typed/racket\n(struct S ([x : Integer]) #:mutable)\n" #t #f)
                         "ASP203"))

  ;; ASP205: impure IO in core
  (check-true "ASP205 catches file->lines in core"
              (has-rule? (analyze-racket-source "core/io.rkt"
                                                "#lang typed/racket\n(define (f p) (file->lines p))\n" #t #f)
                         "ASP205"))

  ;; ASP206: shell mixing IO and >3 logic branches
  (let ([mixed "#lang typed/racket\n(define (s p a b c d)\n  (file->lines p)\n  (if a 1 0)\n  (if b 1 0)\n  (if c 1 0)\n  (if d 1 0))\n"])
    (check-true "ASP206 catches shell mixing IO and >3 branches"
                (has-rule? (analyze-racket-source "shell/s.rkt" mixed #f #f) "ASP206")))

  ;; ASP301: error/raise in core (quoted 'error symbol must NOT trigger ASP301)
  (check-true "ASP301 catches error in core"
              (has-rule? (analyze-racket-source "core/e.rkt"
                                                "#lang typed/racket\n(define (f x) (error 'boom))\n" #t #f)
                         "ASP301"))
  (check-true "ASP301 ignores quoted 'error symbol in core"
              (not (has-rule? (analyze-racket-source "core/q.rkt"
                                                     "#lang typed/racket\n(define (f x) (list 'error x))\n" #t #f)
                              "ASP301")))
  (check-true "ASP301 allows absurd in totality.rkt"
              (not (has-rule? (analyze-racket-source "core/totality.rkt"
                                                     "#lang typed/racket\n(define (absurd x) (error 'absurd))\n" #t #f)
                              "ASP301")))

  ;; ASP302: optional (U T #f) return in core
  (check-true "ASP302 catches (U Integer #f) return in core"
              (has-rule? (analyze-racket-source "core/opt.rkt"
                                                "#lang typed/racket\n(: f (-> Integer (U Integer #f)))\n(define (f x) x)\n" #t #f)
                         "ASP302"))

  ;; ASP303 & ASP304: with-handlers swallowing / discarding evidence
  (let ([swallow "#lang typed/racket\n(define (f) (with-handlers ([exn:fail? (lambda (_e) #f)]) 1))\n"])
    (let ([fs (analyze-racket-source "shell/sw.rkt" swallow #f #f)])
      (check-true "ASP303 catches swallowed #f" (has-rule? fs "ASP303"))
      (check-true "ASP304 catches discarded _e" (has-rule? fs "ASP304"))))

  ;; ASP401-404 & ASP411
  (check-true "ASP401 catches nested map"
              (has-rule? (analyze-racket-source "core/m.rkt"
                                                "#lang typed/racket\n(define (f xs) (map add1 (map sub1 xs)))\n" #t #f)
                         "ASP401"))
  (check-true "ASP403 catches eta-reducible lambda"
              (has-rule? (analyze-racket-source "core/e.rkt"
                                                "#lang typed/racket\n(define (f xs) (map (lambda (x) (add1 x)) xs))\n" #t #f)
                         "ASP403"))
  (check-true "ASP411 catches redundant cond branches"
              (has-rule? (analyze-racket-source "core/c.rkt"
                                                "#lang typed/racket\n(define (f x) (cond [(zero? x) (+ 1 2)] [(positive? x) (+ 1 2)] [else 0]))\n" #t #f)
                         "ASP411"))

  ;; ASP416: Any forbidden outside boundary_parse_paths, allowed inside
  (let ([any-src "#lang typed/racket\n(: p (-> Any Boolean))\n(define (p x) (symbol? x))\n"])
    (check-true "ASP416 rejects Any in core"
                (has-rule? (analyze-racket-source "core/other.rkt" any-src #t #f) "ASP416"))
    (check-true "ASP416 allows Any in boundary_parse_paths"
                (not (has-rule? (analyze-racket-source "core/parse.rkt" any-src #t #t) "ASP416"))))

  ;; End-to-end workspace gate check
  (let ([tmp (make-temporary-file "asp-rkt-test-~a" 'directory)])
    (dynamic-wind
      void
      (lambda ()
        (make-directory (build-path tmp "core"))
        (display-to-file "core_paths = [\"core/**\"]\n" (build-path tmp "aspergillus.toml") #:exists 'replace)
        (display-to-file "#lang typed/racket\n(: ok (-> Integer Integer))\n(define (ok x) x)\n"
                         (build-path tmp "core" "ok.rkt") #:exists 'replace)
        (let ([res (run-racket-gate tmp)])
          (check-true "workspace gate passes on clean workspace" (and (list? res) (null? res)))))
      (lambda () (delete-directory/files tmp #:must-exist? #f))))

  (displayln "ALL ASPERGILLUS RACKET GATE TESTS PASSED"))

(run-tests)
