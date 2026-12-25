import Tests.E2eSupport

/-! Per-domain E2E tests for CstContract goal anti-unification and tactic split. -/

namespace Tests.TemperCstE2E

open Tests.E2eSupport

def jobs (_ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  []

end Tests.TemperCstE2E
