import AspergillusV2.Temper.GenericSop.Types

/-! Pure n-ary Sum-of-Products core library and `SopEquiv` instance emitter (`AspergillusV2.Temper.GenericSop.CoreLib`). -/

namespace AspergillusV2.Temper.GenericSop
open AspergillusV2.Types.Values

private def leafName (s : String) : String :=
  match (s.splitOn ".").reverse with | last :: _ => last | [] => s
private def wrapThere : Nat → String → String
  | 0, b => b | n + 1, b => s!"SopNS.there ({wrapThere n b})"
private def renderProd : Nat → Nat → String
  | _, 0 => "SopNP.nil" | i, 1 => s!"SopNP.cons x{i} SopNP.nil" | i, n + 1 => s!"SopNP.cons x{i} ({renderProd (i + 1) n})"
private def renderProdProof : Nat → Nat → String
  | _, 0 => "cases p with | nil => rfl" | i, n + 1 => s!"cases p with | cons x{i} p => ({renderProdProof (i + 1) n})"
private def renderRightInv : List SopCtorSpec → String
  | [] => "cases r" | c :: rest => s!"cases r with | here p => ({renderProdProof 0 c.fields.length}) | there r => ({renderRightInv rest})"

/-- Emit the flat n-ary Sum-of-Products core (`SopNP`, `SopNS`, `SopEquiv`; de Vries & Löh WGP 2014). -/
def sopCoreLibDecl (isPrivate : Bool) : SopLibraryDecl :=
  let pfx := if isPrivate then "private " else ""
  let tail :=
    " (f : Type → Type) : List Type → Type 1 where\n  | nil : SopNP f []\n" ++
    "  | cons {A : Type} {As : List Type} : f A → SopNP f As → SopNP f (A :: As)\n" ++
    s!"{pfx}inductive SopNS (f : List Type → Type 1) : List (List Type) → Type 1 where\n" ++
    "  | here {xs : List Type} {xss : List (List Type)} : f xs → SopNS f (xs :: xss)\n" ++
    "  | there {xs : List Type} {xss : List (List Type)} : SopNS f xss → SopNS f (xs :: xss)\n" ++
    s!"{pfx}structure SopEquiv (T : Type) (code : List (List Type)) : Type 1 where\n" ++
    "  toRep : T → SopNS (SopNP id) code\n  ofRep : SopNS (SopNP id) code → T\n" ++
    "  left_inv : ∀ x, ofRep (toRep x) = x\n  right_inv : ∀ r, toRep (ofRep r) = r\n"
  { symbolName := NonEmptyText.ofLiteral "SopEquiv"
    source := if isPrivate then NonEmptyText.prependLiteral "private inductive SopNP" tail
              else NonEmptyText.prependLiteral "inductive SopNP" tail }

/-- Emit an exhaustive `SopEquiv <LeafType> [[f1, ...], ...]` instance with closed round-trip proofs. -/
def renderSopEquivInstance (isPrivate : Bool) (code : SopInductiveCode) : SopLibraryDecl :=
  let leaf := leafName code.typeName.raw
  let codeStr := "[" ++ String.intercalate ", " (code.ctors.map fun c => "[" ++ String.intercalate ", " (c.fields.map (·.fieldTypeName.raw)) ++ "]") ++ "]"
  let pairs := code.ctors.zipIdx.map fun (c, idx) =>
    let n := c.fields.length
    let vars := (List.range n).foldl (fun s i => s!"{s} x{i}") ""
    (s!"{leaf}.{leafName c.ctorName.raw}{vars}", wrapThere idx (if n == 0 then "SopNS.here SopNP.nil" else s!"SopNS.here ({renderProd 0 n})"))
  let toBlock := if pairs.isEmpty then "  toRep := fun x => nomatch x" else "  toRep\n" ++ String.intercalate "\n" (pairs.map fun (l, r) => s!"    | {l} => {r}")
  let ofBlock := if pairs.isEmpty then "  ofRep := fun r => nomatch r" else "  ofRep\n" ++ String.intercalate "\n" (pairs.map fun (l, r) => s!"    | {r} => {l}")
  let body := s!"{leaf} : SopEquiv {leaf} {codeStr} where\n{toBlock}\n{ofBlock}\n  left_inv := fun x => by cases x <;> rfl\n  right_inv := fun r => by {renderRightInv code.ctors}\n"
  { symbolName := NonEmptyText.prependLiteral "sopEquiv_" leaf
    source := if isPrivate then NonEmptyText.prependLiteral "private def sopEquiv_" body else NonEmptyText.prependLiteral "def sopEquiv_" body }

end AspergillusV2.Temper.GenericSop
