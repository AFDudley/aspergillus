#lang typed/racket

;; Parses a consumer's `aspergillus.toml` (`core_paths = [...]` and optional
;; `boundary_parse_paths = [...]`) using pure regex/glob matching.

(provide (struct-out CoreDecl)
         parse-aspergillus-toml
         path-in-core?
         path-is-boundary-parse?)

(struct CoreDecl
  ([core-globs : (Listof String)]
   [boundary-globs : (Listof String)])
  #:transparent)

(: extract-string-array (-> String String (Listof String)))
(define (extract-string-array text key)
  (let ([m (regexp-match (pregexp (format "(?m:^\\s*~a\\s*=\\s*\\[([^\\]]*)\\])" (regexp-quote key)))
                         text)])
    (if (and m (second m))
        (let ([body (second m)])
          (if (string? body)
              (for/list : (Listof String)
                ([hit (in-list (regexp-match* #px"\"([^\"]+)\"" body #:match-select cadr))])
                (if (string? hit) hit ""))
              '()))
        '())))

(: parse-aspergillus-toml (-> String (U CoreDecl String)))
(define (parse-aspergillus-toml text)
  (if (regexp-match? #px"(?m:^\\s*core_paths\\s*=\\s*\\[)" text)
      (CoreDecl (extract-string-array text "core_paths")
                (extract-string-array text "boundary_parse_paths"))
      "aspergillus.toml is missing required `core_paths = [...]` declaration"))

(: glob->pregexp (-> String PRegexp))
(define (glob->pregexp g)
  (let* ([escaped (regexp-quote g)]
         [step1 (string-replace escaped "\\*\\*/" "(?:.*/)?")]
         [step2 (string-replace step1 "\\*\\*" ".*")]
         [step3 (string-replace step2 "\\*" "[^/]*")])
    (pregexp (format "^~a$" step3))))

(: matches-any-glob? (-> String (Listof String) Boolean))
(define (matches-any-glob? rel-path globs)
  (ormap (lambda ([g : String]) (regexp-match? (glob->pregexp g) rel-path)) globs))

(: path-in-core? (-> CoreDecl String Boolean))
(define (path-in-core? decl rel-path)
  (matches-any-glob? rel-path (CoreDecl-core-globs decl)))

(: path-is-boundary-parse? (-> CoreDecl String Boolean))
(define (path-is-boundary-parse? decl rel-path)
  (matches-any-glob? rel-path (CoreDecl-boundary-globs decl)))
