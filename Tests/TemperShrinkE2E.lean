import Tests.E2eSupport

/-! Per-domain E2E tests for ShrinkProof grind-with-lemmas and InfoTree redundancy. -/

namespace Tests.TemperShrinkE2E

open Tests.E2eSupport

def jobs (_ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  []

end Tests.TemperShrinkE2E
