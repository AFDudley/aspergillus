import Tests.E2eSupport

/-! Per-domain E2E tests for Temper structured diagnostics. -/

namespace Tests.TemperDiagsE2E

open Tests.E2eSupport

def jobs (_ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  []

end Tests.TemperDiagsE2E
