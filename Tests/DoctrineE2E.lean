import Tests.E2eSupport

/-! Per-domain E2E tests for `AspergillusV2` universal doctrine enforcement. -/

namespace Tests.DoctrineE2E

open Tests.E2eSupport

def jobs (_ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  []

end Tests.DoctrineE2E
