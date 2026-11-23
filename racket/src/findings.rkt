#lang typed/racket

;; Canonical Aspergillus finding representation for Racket workspaces.

(provide (struct-out AspFinding)
         render-finding
         exit-code-for-findings)

(struct AspFinding
  ([path : String]
   [line : Positive-Integer]
   [rule-id : String]
   [detail : String]
   [blocking? : Boolean])
  #:transparent)

(: render-finding (-> AspFinding String))
(define (render-finding f)
  (format "~a:~a: ~a — ~a"
          (AspFinding-path f)
          (AspFinding-line f)
          (AspFinding-rule-id f)
          (AspFinding-detail f)))

(: exit-code-for-findings (-> (Listof AspFinding) Natural))
(define (exit-code-for-findings fs)
  (if (ormap AspFinding-blocking? fs) 1 0))
