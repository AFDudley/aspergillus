import Tests.E2eSupport

/-! Per-domain E2E tests for PolyHoist full-scope binder tracking and closure-lifting. -/

namespace Tests.TemperPolyE2E

open Tests.E2eSupport

def jobs (_ctx : E2eCtx) : List (String × IO (Except String Unit)) :=
  []

end Tests.TemperPolyE2E
