import Lean

namespace FixturePureCoreBad

namespace Core

/-- (a) `exceptStringReturn` violation: a non-`Prop` pure-core declaration
returning `Except String _`. -/
def parseLimit (s : String) : Except String Nat :=
  if s == "" then .error "empty" else .ok s.length

/-- (b) `partialOrUnsafe` violation: `partial def` under the pure-core scope. -/
partial def spin (n : Nat) : Nat :=
  spin (n + 1)

/-- (b) `partialOrUnsafe` violation: `unsafe def` under the pure-core scope. -/
unsafe def unsafeIdentity (n : Nat) : Nat :=
  n

/-- (c) `impureCoreOp` violation: references `IO` and string interpolation. -/
def logResult (x : Nat) : IO Unit :=
  IO.println s!"result = {x}"

/-- (c) `impureCoreOp` violation: references a `Lean.Json` boundary operation. -/
def toJsonInCore (x : Nat) : Lean.Json :=
  Lean.Json.mkObj [("value", Lean.Json.num x)]

/-- (d) `deadDeclaration` violation: never called from `entryPoint`. -/
def orphanHelper (x : Nat) : Nat := x + 7

/-- (e) `alphaClone` violation pair, member 1. -/
def computeScore (x : Nat) : Nat :=
  match x with
  | 0 => 1
  | n + 1 => n + n

/-- (e) `alphaClone` violation pair, member 2 (renamed binders only). -/
def computeTally (y : Nat) : Nat :=
  match y with
  | 0 => 1
  | m + 1 => m + m

def entryPoint (x : Nat) : Nat :=
  computeScore x + computeTally x

end Core

namespace Excluded

/-- `allowedPrefixes`-carved-out `unsafe`/`partial` pair: would trip
`partialOrUnsafe` if `PureCoreRule.allowedPrefixes` did not exempt it. -/
def ignoredUnsafeLike (x : Nat) : Nat := x + 1

partial def ignoredSpin (n : Nat) : Nat :=
  ignoredSpin (n + 1)

/-- `allowedPrefixes`-carved-out `Except String` return: would trip
`exceptStringReturn` if not exempted. -/
def ignoredExceptReturn (s : String) : Except String Nat :=
  if s == "" then .error "empty" else .ok s.length

/-- `allowedPrefixes`-carved-out orphan: would trip `deadDeclaration` if not
exempted (it is never called from `Core.entryPoint` either). -/
def ignoredOrphan (x : Nat) : Nat := x + 99

/-- `allowedPrefixes`-carved-out clone pair: structurally identical to
`Core.computeScore`/`Core.computeTally` modulo binder names, but would only
trip `alphaClone` if `CloneRule.allowedPrefixes` did not exempt it. -/
def ignoredClone1 (x : Nat) : Nat :=
  match x with
  | 0 => 1
  | n + 1 => n + n

def ignoredClone2 (y : Nat) : Nat :=
  match y with
  | 0 => 1
  | m + 1 => m + m

end Excluded

end FixturePureCoreBad
