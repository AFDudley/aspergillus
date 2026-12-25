import Tests.E2eSupport

/-! Per-domain E2E tests for dead-private discovery unification. -/

namespace Tests.TemperDeadPrivE2E

open Tests.E2eSupport

def jobs (_ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  []

end Tests.TemperDeadPrivE2E
