import Lean

namespace FixturePureCoreClean

namespace Core

def addOne (x : Nat) : Nat := x + 1

def addOneTwice (x : Nat) : Nat := x + 1 + 1

def addTwo (x : Nat) : Nat := x + 2

def subOne (x : Nat) : Nat :=
  match x with
  | 0 => 0
  | n + 1 => n

def helperUsed (x : Nat) : Nat := addOne x + addOneTwice x + addTwo x + subOne x

def entryPoint (x : Nat) : Nat := helperUsed x

end Core

namespace Boundary

def describe (x : Nat) : String :=
  if x = 0 then "zero" else "nonzero"

def toJson (x : Nat) : Lean.Json :=
  Lean.Json.mkObj [("value", Lean.Json.num x)]

def log (msg : String) : IO Unit :=
  IO.println msg

partial def loopForever (n : Nat) : Nat :=
  loopForever (n + 1)

def parseWire (s : String) : Except String Nat :=
  if s == "" then .error "empty" else .ok s.length

end Boundary

end FixturePureCoreClean
