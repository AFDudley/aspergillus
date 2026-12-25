import Tests.E2eSupport

/-! Per-domain E2E tests for Temper 100-col emitted helper formatting. -/

namespace Tests.TemperFormatE2E

open Tests.E2eSupport

def jobs (_ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  []

end Tests.TemperFormatE2E
