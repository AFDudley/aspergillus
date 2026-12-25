import Tests.E2eSupport

/-! Per-domain E2E tests for unified check/apply TemperPlan. -/

namespace Tests.TemperUnifiedE2E

open Tests.E2eSupport

def jobs (_ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  []

end Tests.TemperUnifiedE2E
