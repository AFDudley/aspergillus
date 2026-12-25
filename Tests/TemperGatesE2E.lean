import Tests.E2eSupport

/-! Per-domain E2E tests for Trampoline activation gates. -/

namespace Tests.TemperGatesE2E

open Tests.E2eSupport

def jobs (_ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  []

end Tests.TemperGatesE2E
