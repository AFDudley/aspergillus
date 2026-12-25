import Tests.E2eSupport

/-! Per-domain E2E tests for FCA Bundle InfoTree projection co-rewrite. -/

namespace Tests.TemperBundleE2E

open Tests.E2eSupport

def jobs (_ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  []

end Tests.TemperBundleE2E
