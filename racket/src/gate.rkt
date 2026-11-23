#lang typed/racket

;; Imperative shell CLI for `aspergillus-racket-gate`.
;; Walks a workspace, reads `aspergillus.toml`, runs pure `analyze-racket-source`
;; over every `.rkt` file, prints `path:line: ASPnnn`, and exits 0/1.

(provide run-racket-gate)

(require "findings.rkt"
         "core_declaration.rkt"
         "rules.rkt")

(: collect-rkt-files (-> Path (Listof Path)))
(define (collect-rkt-files dir)
  (for/fold ([acc : (Listof Path) '()])
            ([entry (in-list (directory-list dir #:build? #t))])
    (let ([name (path->string (or (file-name-from-path entry) entry))])
      (cond
        [(or (string=? name ".git") (string=? name "compiled") (string=? name ".worktrees")) acc]
        [(directory-exists? entry) (append (collect-rkt-files entry) acc)]
        [(string-suffix? name ".rkt") (cons entry acc)]
        [else acc]))))

(: rel-posix-path (-> Path Path String))
(define (rel-posix-path root full)
  (some-system-path->string (find-relative-path root full)))

(: run-racket-gate (-> Path (U (Listof AspFinding) String)))
(define (run-racket-gate workspace)
  (let ([toml-path (build-path workspace "aspergillus.toml")])
    (if (not (file-exists? toml-path))
        (format "missing required ~a" (path->string toml-path))
        (let ([decl (parse-aspergillus-toml (file->string toml-path))])
          (if (string? decl)
              decl
              (let ([files (collect-rkt-files workspace)])
                (for/fold ([acc : (Listof AspFinding) '()])
                          ([p (in-list files)])
                  (let* ([rel (rel-posix-path workspace p)]
                         [src (file->string p)]
                         [fs (analyze-racket-source rel src
                                                    (path-in-core? decl rel)
                                                    (path-is-boundary-parse? decl rel))])
                    (append fs acc)))))))))

(module+ main
  (let* ([args (vector->list (current-command-line-arguments))]
         [target (if (null? args) (current-directory) (string->path (first args)))]
         [res (run-racket-gate target)])
    (cond
      [(string? res)
       (eprintf "aspergillus-racket-gate error: ~a\n" res)
       (exit 2)]
      [else
       (for ([f (in-list res)])
         (displayln (render-finding f)))
       (exit (exit-code-for-findings res))])))
