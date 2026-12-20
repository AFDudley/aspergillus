import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.KernelEnv

/-!
  Pure deterministic concept naming (`AspergillusV2.Temper.Naming`).

  Resolves every `Fca` concept deterministically with zero gensym numbers:
  1. Reuse any existing `structure` in `env` with Di-Cosmo-isomorphic fields.
  2. Match compound nouns parsed from an optional `glossary.md` text input.
  3. Synthesize a PascalCase compound identifier from predicate and carrier stems.
  4. On incompatible collision with an existing declaration in `env`, return
     `.skippedCollision` instead of appending `_1`, `_2`, etc.

  Invariants:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel.
  - Zero raw primitives (`String`, `Nat`, `Bool`, `Option`, ...) in any domain `structure`
    or `inductive` field.
  - Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace AspergillusV2.Temper.Naming

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.KernelEnv

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- One compound-noun entry parsed from a repository `glossary.md`. -/
structure GlossaryEntry where
  term     : NonEmptyText
  keywords : List NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Canonicalized field signature used for Di-Cosmo isomorphism matching across structures. -/
structure FieldTypeSig where
  fieldName        : NonEmptyText
  canonicalTypeKey : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Extracted signature of an existing non-indexed single-constructor `structure` in `env`. -/
structure ExistingStructSig where
  structName : Lean.Name
  fields     : List FieldTypeSig
  deriving Repr, BEq, DecidableEq

/-- Inputs required to deterministically name one `Fca` concept. -/
structure ConceptNameSpec where
  conceptIndex   : FiniteCount
  predicateStems : List NonEmptyText
  carrierStems   : List NonEmptyText
  fields         : List FieldTypeSig
  deriving Repr, BEq, DecidableEq

/-- Provenance of a resolved concept name. -/
inductive NameOrigin where
  | reusedExisting
  | fromGlossary
  | synthesizedPascal
  deriving Repr, BEq, DecidableEq

/-- Closed result of resolving a single `Fca` concept name (zero numeric gensym suffixes). -/
inductive NamingOutcome where
  | resolved         (name : Lean.Name) (origin : NameOrigin) (detail : NonEmptyText)
  | skippedCollision (attemptedName : Lean.Name) (detail : NonEmptyText)
  deriving Repr, BEq, DecidableEq

/-- Per-concept deterministic naming resolution record. -/
structure ResolvedConceptName where
  conceptIndex : FiniteCount
  outcome      : NamingOutcome
  deriving Repr, BEq, DecidableEq

/-! ### Section 2: Gensym Detection & Pure Identifier Normalization -/

private def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def skipTrailingDigits : List Char → List Char
  | c :: rest => if isAsciiDigit c then skipTrailingDigits rest else c :: rest
  | [] => []

/-- True iff the reversed character list begins with one or more ASCII digits immediately
    followed by `'_'` (i.e., original string ends with `_<digits>`). -/
def hasNumericGensymSuffixRev : List Char → Bool
  | c :: rest =>
    if isAsciiDigit c then
      match skipTrailingDigits rest with
      | '_' :: _ => true
      | _ => false
    else false
  | [] => false

/-- True iff `s` ends with a numeric gensym suffix `_<digits>` (e.g. `Foo_1`, `State_42`). -/
def hasNumericGensymSuffix (s : String) : Bool :=
  hasNumericGensymSuffixRev s.toList.reverse

private theorem skipTrailingDigits_of_not_underscore {cs : List Char} (h : '_' ∉ cs) :
    '_' ∉ skipTrailingDigits cs := by
  induction cs with
  | nil => exact h
  | cons c rest ih =>
    unfold skipTrailingDigits
    split
    · exact ih (fun hm => h (List.mem_cons_of_mem _ hm))
    · exact h

@[simp] theorem hasNumericGensymSuffixRev_nil : hasNumericGensymSuffixRev [] = false := rfl

/-- Any character list containing no `'_'` cannot end with a numeric `_<digits>` gensym suffix. -/
theorem hasNumericGensymSuffixRev_of_not_mem {cs : List Char} (h : '_' ∉ cs) :
    hasNumericGensymSuffixRev cs = false := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    simp only [hasNumericGensymSuffixRev]
    by_cases hd : isAsciiDigit c = true
    · simp only [hd, ite_true]
      have hrest : '_' ∉ rest := fun hm => h (List.mem_cons_of_mem _ hm)
      have hskip := skipTrailingDigits_of_not_underscore hrest
      cases hsr : skipTrailingDigits rest with
      | nil => rfl
      | cons d ds =>
        have hne : d ≠ '_' := fun hd' => hskip (by rw [hsr, hd']; simp)
        split
        · rename_i heq; cases heq; exact absurd rfl hne
        · rfl
    · have hdf : isAsciiDigit c = false := by cases hv : isAsciiDigit c <;> simp_all
      simp [hdf]

theorem hasNumericGensymSuffix_of_not_mem {s : String} (h : '_' ∉ s.toList) :
    hasNumericGensymSuffix s = false := by
  unfold hasNumericGensymSuffix
  apply hasNumericGensymSuffixRev_of_not_mem
  intro hm
  exact h (List.mem_reverse.mp hm)

private def isAsciiAlphaNum (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')

private def isAsciiUpper (c : Char) : Bool :=
  'A' ≤ c && c ≤ 'Z'

private def toAsciiUpper (c : Char) : Char :=
  if 'a' ≤ c && c ≤ 'z' then Char.ofNat (c.toNat - 32) else c

private def toAsciiLower (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

private theorem toAsciiUpper_ne_underscore {c : Char} (hcNe : c ≠ '_') :
    toAsciiUpper c ≠ '_' := by
  unfold toAsciiUpper
  by_cases hc : ('a' ≤ c && c ≤ 'z') = true
  · simp only [hc, ite_true]
    intro h
    have hnat := congrArg Char.toNat h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have h1 : 97 ≤ c.toNat := hc.1
    have h2 : c.toNat ≤ 122 := hc.2
    have hvalid : (c.toNat - 32).isValidChar := Or.inl (by omega)
    have hval : (Char.ofNat (c.toNat - 32)).toNat = c.toNat - 32 := by
      unfold Char.ofNat Char.ofNatAux
      rw [dite_eq_left hvalid]
      rfl
    rw [hval] at hnat
    change c.toNat - 32 = 95 at hnat
    omega
  · have hcf : ('a' ≤ c && c ≤ 'z') = false := by cases hv : ('a' ≤ c && c ≤ 'z') <;> simp_all
    simp only [hcf, Bool.false_eq_true, ite_false]
    exact hcNe

private theorem isAsciiAlphaNum_ne_underscore {c : Char} (h : isAsciiAlphaNum c = true) : c ≠ '_' := by
  intro heq
  subst heq
  revert h
  decide

private def stripTrailingGensymChars (cs : List Char) : List Char :=
  let rev := cs.reverse
  let stripped :=
    match rev with
    | c :: rest =>
      if isAsciiDigit c then
        match skipTrailingDigits rest with
        | '_' :: tail => tail
        | other => other
      else rev
    | [] => []
  stripped.reverse

private def splitAlphaNumGo : List Char → List Char → List (List Char) → List (List Char)
  | [], cur, acc =>
    let acc' := if cur.isEmpty then acc else cur.reverse :: acc
    acc'.reverse
  | c :: rest, cur, acc =>
    if isAsciiAlphaNum c then
      if isAsciiUpper c && !cur.isEmpty then
        splitAlphaNumGo rest [c] (cur.reverse :: acc)
      else
        splitAlphaNumGo rest (c :: cur) acc
    else
      let acc' := if cur.isEmpty then acc else cur.reverse :: acc
      splitAlphaNumGo rest [] acc'

private theorem splitAlphaNumGo_no_underscore :
    ∀ (inp cur : List Char) (acc : List (List Char)),
      (∀ c ∈ cur, c ≠ '_') →
      (∀ tok ∈ acc, '_' ∉ tok) →
      ∀ tok ∈ splitAlphaNumGo inp cur acc, '_' ∉ tok
  | [], cur, acc, hCur, hAcc, tok, hTok => by
    unfold splitAlphaNumGo at hTok
    rw [List.mem_reverse] at hTok
    split at hTok
    · exact hAcc tok hTok
    · rcases List.mem_cons.mp hTok with rfl | hm
      · intro hu; exact hCur '_' (List.mem_reverse.mp hu) rfl
      · exact hAcc tok hm
  | c :: rest, cur, acc, hCur, hAcc, tok, hTok => by
    unfold splitAlphaNumGo at hTok
    by_cases hAlnum : isAsciiAlphaNum c = true
    · simp only [hAlnum, ite_true] at hTok
      have hcNe : c ≠ '_' := isAsciiAlphaNum_ne_underscore hAlnum
      split at hTok
      · apply splitAlphaNumGo_no_underscore rest [c] (cur.reverse :: acc)
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hnil
          · exact hcNe
          · cases hnil
        · intro t ht; rcases List.mem_cons.mp ht with rfl | hm
          · intro hu; exact hCur '_' (List.mem_reverse.mp hu) rfl
          · exact hAcc t hm
        · exact hTok
      · apply splitAlphaNumGo_no_underscore rest (c :: cur) acc
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hm
          · exact hcNe
          · exact hCur x hm
        · exact hAcc
        · exact hTok
    · have hAlnumF : isAsciiAlphaNum c = false := by
        cases hv : isAsciiAlphaNum c <;> simp_all
      simp only [hAlnumF, Bool.false_eq_true, ite_false] at hTok
      apply splitAlphaNumGo_no_underscore rest []
        (if cur.isEmpty then acc else cur.reverse :: acc)
      · intro _ hx; cases hx
      · intro t ht
        split at ht
        · exact hAcc t ht
        · rcases List.mem_cons.mp ht with rfl | hm
          · intro hu; exact hCur '_' (List.mem_reverse.mp hu) rfl
          · exact hAcc t hm
      · exact hTok

private def capitalizeChars : List Char → List Char
  | [] => []
  | c :: rest => toAsciiUpper c :: rest

private theorem capitalizeChars_no_underscore {cs : List Char} (h : '_' ∉ cs) :
    '_' ∉ capitalizeChars cs := by
  cases cs with
  | nil => simp [capitalizeChars]
  | cons c rest =>
    intro hm
    rcases List.mem_cons.mp hm with heq | hrest
    · exact toAsciiUpper_ne_underscore (fun hc => h (by rw [hc]; simp)) heq.symm
    · exact h (List.mem_cons_of_mem _ hrest)

private def flattenChars : List (List Char) → List Char
  | [] => []
  | x :: xs => x ++ flattenChars xs

private theorem flattenChars_no_underscore {xs : List (List Char)}
    (h : ∀ x ∈ xs, '_' ∉ x) : '_' ∉ flattenChars xs := by
  induction xs with
  | nil => simp [flattenChars]
  | cons x rest ih =>
    intro hm
    rcases List.mem_append.mp hm with hx | hrest
    · exact h x (by simp) hx
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hrest

private def toPascalChars (s : String) : List Char :=
  let cleaned := stripTrailingGensymChars s.toList
  let tokens := splitAlphaNumGo cleaned [] []
  flattenChars (tokens.map capitalizeChars)

theorem toPascalChars_no_underscore (s : String) : '_' ∉ toPascalChars s := by
  unfold toPascalChars
  apply flattenChars_no_underscore
  intro tok htok
  rcases List.mem_map.mp htok with ⟨raw, hraw, rfl⟩
  apply capitalizeChars_no_underscore
  exact splitAlphaNumGo_no_underscore (stripTrailingGensymChars s.toList) [] []
    (fun _ h => by cases h) (fun _ h => by cases h) raw hraw

/-- Convert an arbitrary stem or glossary compound noun into a clean PascalCase ASCII token
    with zero underscores and zero trailing `_<digits>` gensym suffixes. -/
def toPascalToken (s : String) : String :=
  String.ofList (toPascalChars s)

theorem toPascalToken_no_underscore (s : String) : '_' ∉ (toPascalToken s).toList := by
  simpa [toPascalToken, String.toList_ofList] using toPascalChars_no_underscore s

@[simp] theorem toPascalToken_no_gensym (s : String) :
    hasNumericGensymSuffix (toPascalToken s) = false :=
  hasNumericGensymSuffix_of_not_mem (toPascalToken_no_underscore s)

private def toLowerAscii (s : String) : String :=
  String.ofList (s.toList.map toAsciiLower)

private def stemKeywords (s : String) : List String :=
  let toks := splitAlphaNumGo (stripTrailingGensymChars s.toList) [] []
  toks.filterMap fun cs =>
    let lw := toLowerAscii (String.ofList cs)
    if lw.length ≥ 2 then some lw else none

private def dedupConsecStrings : List String → List String
  | [] => []
  | [x] => [x]
  | a :: b :: rest =>
    if a == b then dedupConsecStrings (b :: rest)
    else a :: dedupConsecStrings (b :: rest)

private theorem dedupConsecStrings_mem_imp {xs : List String} {s : String}
    (h : s ∈ dedupConsecStrings xs) : s ∈ xs := by
  induction xs with
  | nil => simp [dedupConsecStrings] at h
  | cons a rest ih =>
    cases rest with
    | nil => simpa [dedupConsecStrings] using h
    | cons b rs =>
      unfold dedupConsecStrings at h
      split at h
      · exact List.mem_cons_of_mem _ (ih h)
      · rcases List.mem_cons.mp h with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hm)

private theorem dedupConsecStrings_no_underscore {xs : List String}
    (h : ∀ x ∈ xs, '_' ∉ x.toList) :
    ∀ x ∈ dedupConsecStrings xs, '_' ∉ x.toList :=
  fun x hx => h x (dedupConsecStrings_mem_imp hx)

private def joinStrings : List String → String
  | [] => ""
  | s :: ss => s ++ joinStrings ss

private theorem joinStrings_no_underscore {xs : List String}
    (h : ∀ x ∈ xs, '_' ∉ x.toList) : '_' ∉ (joinStrings xs).toList := by
  induction xs with
  | nil => simp [joinStrings]
  | cons x rest ih =>
    intro hm
    simp only [joinStrings, String.toList_append, List.mem_append] at hm
    rcases hm with hx | hrest
    · exact h x (by simp) hx
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hrest

/-! ### Section 3: `glossary.md` Parser & Existing-Structure Extractor -/

private def extractBulletTerm? (line : String) : Option String :=
  let t := line.trimAscii.toString
  if t.startsWith "### " then
    let rest := (t.drop 4).toString.trimAscii.toString
    let tok := toPascalToken ((rest.takeWhile fun c => c != ':' && c != '—' && c != '-').toString)
    if tok.isEmpty then none else some tok
  else if t.startsWith "- **" || t.startsWith "* **" then
    let after := (t.drop 4).toString
    let parts := after.splitOn "**"
    match parts with
    | head :: _ =>
      let tok := toPascalToken head
      if tok.isEmpty then none else some tok
    | [] => none
  else if t.startsWith "- `" || t.startsWith "* `" then
    let after := (t.drop 3).toString
    let parts := after.splitOn "`"
    match parts with
    | head :: _ =>
      let tok := toPascalToken head
      if tok.isEmpty then none else some tok
    | [] => none
  else if t.startsWith "| " && !t.startsWith "| ---" && !t.startsWith "| Term" then
    let cols := (t.drop 2).toString.splitOn "|"
    match cols with
    | head :: _ =>
      let tok := toPascalToken head
      if tok.isEmpty then none else some tok
    | [] => none
  else none

/-- Parse compound-noun entries from a `glossary.md` document. -/
def parseGlossaryMarkdown (mdText : String) : List GlossaryEntry :=
  let rawEntries := (mdText.splitOn "\n").filterMap fun line =>
    match extractBulletTerm? line with
    | none => none
    | some termTok =>
      match NonEmptyText.parse termTok with
      | .error _ => none
      | .ok termNe =>
        let kws := (stemKeywords termTok ++ stemKeywords line).foldl
          (init := (([] : List NonEmptyText), ({} : Std.HashSet String)))
          fun (acc, seen) k =>
            if seen.contains k then (acc, seen)
            else
              match NonEmptyText.parse k with
              | .ok kn => (kn :: acc, seen.insert k)
              | .error _ => (acc, seen)
        some { term := termNe, keywords := kws.1.reverse }
  rawEntries.mergeSort fun a b => a.term.raw ≤ b.term.raw

/-- Binder-name-erased canonical string key for an `Expr` (for Di-Cosmo field isomorphism). -/
def canonicalExprKey : Expr → String
  | .bvar i => s!"#{i}"
  | .fvar id => s!"fv:{id.name}"
  | .mvar id => s!"mv:{id.name}"
  | .sort _ => "Sort"
  | .const nm _ => s!"C:{nm}"
  | .app f a => s!"({canonicalExprKey f} {canonicalExprKey a})"
  | .lam _ d b _ => s!"(lam {canonicalExprKey d} => {canonicalExprKey b})"
  | .forallE _ d b _ => s!"(pi {canonicalExprKey d} -> {canonicalExprKey b})"
  | .letE _ t v b _ => s!"(let {canonicalExprKey t} := {canonicalExprKey v}; {canonicalExprKey b})"
  | .lit (.natVal n) => s!"n:{n}"
  | .lit (.strVal s) => s!"s:{s}"
  | .mdata _ e => canonicalExprKey e
  | .proj sn idx e => s!"(proj {sn}.{idx} {canonicalExprKey e})"

private theorem sizeOf_peelMData_le (e : Expr) : sizeOf (peelMData e) ≤ sizeOf e := by
  induction e with
  | mdata _ inner ih => exact Nat.le_trans ih (by simp)
  | _ => exact Nat.le_refl _

private def extractCtorFieldSigs (numParams numFields depth : Nat)
    (cur : Expr) (acc : List FieldTypeSig) : List FieldTypeSig :=
  if depth ≥ numParams + numFields then acc.reverse
  else
    match h : peelMData cur with
    | .forallE binderName dom body _ =>
      have _hsub : sizeOf body < sizeOf cur := by
        have hle := sizeOf_peelMData_le cur
        rw [h] at hle
        simp only [Expr.forallE.sizeOf_spec] at hle
        omega
      let acc' :=
        if depth < numParams then acc
        else
          let fn := NonEmptyText.ofOr "field" (toString binderName)
          let key := NonEmptyText.ofOr "Type" (canonicalExprKey dom)
          { fieldName := fn, canonicalTypeKey := key } :: acc
      extractCtorFieldSigs numParams numFields (depth + 1) body acc'
    | _ => acc.reverse
termination_by sizeOf cur

/-- Extract field signatures for all non-indexed single-constructor non-`Prop` structures
    in `env` (restricted to `targetModules` when non-empty; `loadExts := false`-safe). -/
def extractExistingStructSigs (env : Environment) (targetModules : List NonEmptyText) :
    List ExistingStructSig :=
  let modSet := targetModules.foldl (fun s m => s.insert m.raw) ({} : Std.HashSet String)
  let constMap := envConstMap env
  let raw := constMap.fold (init := ([] : List ExistingStructSig)) fun acc nm ci =>
    match ci with
    | .inductInfo iv =>
      if iv.numIndices != 0 || iv.ctors.length != 1 then acc
      else if nm.isInternal || nm.hasMacroScopes then acc
      else
        let inScope :=
          if targetModules.isEmpty then true
          else
            match env.getModuleIdxFor? nm with
            | some idx =>
              match env.header.moduleNames[idx.toNat]? with
              | some mn => modSet.contains mn.toString
              | none => false
            | none => true
        if !inScope then acc
        else
          match iv.ctors with
          | [ctorName] =>
            match constMap[ctorName]? with
            | some (.ctorInfo cv) =>
              let fields := extractCtorFieldSigs cv.numParams cv.numFields 0 cv.type []
              if fields.isEmpty then acc
              else { structName := nm, fields := fields } :: acc
            | _ => acc
          | _ => acc
    | _ => acc
  raw.mergeSort fun a b => a.structName.toString ≤ b.structName.toString

/-! ### Section 4: Di-Cosmo Matching, Glossary Lookup, Synthesis & Resolution -/

/-- Canonical sorted multiset of field type keys (for Di-Cosmo structure isomorphism). -/
def canonicalFieldTypeKeys (fields : List FieldTypeSig) : List String :=
  (fields.map (·.canonicalTypeKey.raw)).mergeSort (· ≤ ·)

/-- True iff two non-empty field telescopes are Di-Cosmo isomorphic (identical multiset of
    canonical field types up to permutation and field renaming). -/
def isDiCosmoIsomorphic (a b : List FieldTypeSig) : Bool :=
  !a.isEmpty && canonicalFieldTypeKeys a == canonicalFieldTypeKeys b

/-- Deterministically find the first existing structure whose fields are Di-Cosmo isomorphic
    to `fields`. -/
def findIsomorphicStruct (existing : List ExistingStructSig) (fields : List FieldTypeSig) :
    Option ExistingStructSig :=
  let sorted := existing.mergeSort fun a b => a.structName.toString ≤ b.structName.toString
  sorted.find? fun s => isDiCosmoIsomorphic s.fields fields

private def keywordOverlapScore (entry : GlossaryEntry) (targetKws : Std.HashSet String) : Nat :=
  entry.keywords.foldl (init := 0) fun acc kw =>
    if targetKws.contains kw.raw then acc + 1 else acc

/-- Deterministically match the highest-overlap `GlossaryEntry` for `spec` (zero guessing;
    ties broken lexicographically by `term.raw`). -/
def matchGlossaryTerm (glossary : List GlossaryEntry) (spec : ConceptNameSpec) :
    Option GlossaryEntry :=
  let targetSet :=
    (spec.predicateStems ++ spec.carrierStems).foldl (init := ({} : Std.HashSet String))
      fun acc stem =>
        (stemKeywords stem.raw).foldl (fun s kw => s.insert kw) acc
  if targetSet.isEmpty then none
  else
    let scored := glossary.filterMap fun entry =>
      let score := keywordOverlapScore entry targetSet
      if score > 0 then some (score, entry) else none
    let best := scored.mergeSort fun (s1, e1) (s2, e2) =>
      s1 > s2 || (s1 == s2 && e1.term.raw ≤ e2.term.raw)
    match best with
    | (_, entry) :: _ => some entry
    | [] => none

/-- Synthesize a clean PascalCase compound identifier from predicate stems followed by carrier
    stems (e.g. `["valid"]` + `["state"]` → `"ValidState"`). Never produces `'_'` or `_<digits>`. -/
def synthesizePascalName (spec : ConceptNameSpec) : NonEmptyText :=
  let rawToks := (spec.predicateStems ++ spec.carrierStems).map fun s => toPascalToken s.raw
  let nonEmpty := rawToks.filter (fun s => !s.isEmpty)
  let deduped := dedupConsecStrings nonEmpty
  let joined := joinStrings deduped
  NonEmptyText.ofOr "ConceptBundle" joined

theorem synthesizePascalName_no_underscore (spec : ConceptNameSpec) :
    '_' ∉ (synthesizePascalName spec).raw.toList := by
  unfold synthesizePascalName NonEmptyText.ofOr
  dsimp only
  split
  · apply joinStrings_no_underscore
    apply dedupConsecStrings_no_underscore
    intro tok htok
    have hmem := (List.mem_filter.mp htok).1
    rcases List.mem_map.mp hmem with ⟨st, _, rfl⟩
    exact toPascalToken_no_underscore st.raw
  · decide

/-- True iff a `Lean.Name` carries a numeric gensym suffix (either a `.num` final component
    or a `.str` final component ending in `_<digits>`). -/
def hasNumericGensymSuffixName : Lean.Name → Bool
  | .anonymous => false
  | .num _ _ => true
  | .str _ s => hasNumericGensymSuffix s

@[simp] theorem hasNumericGensymSuffixName_anonymous :
    hasNumericGensymSuffixName .anonymous = false := rfl

@[simp] theorem hasNumericGensymSuffixName_num (p : Lean.Name) (n : Nat) :
    hasNumericGensymSuffixName (.num p n) = true := rfl

@[simp] theorem hasNumericGensymSuffixName_str (p : Lean.Name) (s : String) :
    hasNumericGensymSuffixName (.str p s) = hasNumericGensymSuffix s := rfl

private def qualifyName (ns : Lean.Name) (shortTok : String) : Lean.Name :=
  if ns.isAnonymous then Lean.Name.mkStr1 shortTok else ns.str shortTok

private theorem qualifyName_no_gensym (ns : Lean.Name) {shortTok : String}
    (h : '_' ∉ shortTok.toList) :
    hasNumericGensymSuffixName (qualifyName ns shortTok) = false := by
  unfold qualifyName
  split <;> exact hasNumericGensymSuffix_of_not_mem h

/-- Candidate short token and origin chosen before checking `existingDeclNames` for collision. -/
def chooseCandidateToken (glossary : List GlossaryEntry) (spec : ConceptNameSpec) :
    NonEmptyText × NameOrigin :=
  match matchGlossaryTerm glossary spec with
  | some g =>
    let tok := toPascalToken g.term.raw
    match NonEmptyText.parse tok with
    | .ok ne => (ne, .fromGlossary)
    | .error _ => (synthesizePascalName spec, .synthesizedPascal)
  | none => (synthesizePascalName spec, .synthesizedPascal)

theorem chooseCandidateToken_no_underscore (glossary : List GlossaryEntry) (spec : ConceptNameSpec) :
    '_' ∉ (chooseCandidateToken glossary spec).1.raw.toList := by
  unfold chooseCandidateToken
  cases matchGlossaryTerm glossary spec with
  | none => exact synthesizePascalName_no_underscore spec
  | some g =>
    dsimp only
    cases hp : NonEmptyText.parse (toPascalToken g.term.raw) with
    | error _ => exact synthesizePascalName_no_underscore spec
    | ok ne =>
      dsimp only
      have hraw : ne.raw = toPascalToken g.term.raw := by
        rcases ne with ⟨r, hr⟩
        unfold NonEmptyText.parse at hp
        split at hp <;> simp_all
      rw [hraw]
      exact toPascalToken_no_underscore g.term.raw

/-- Deterministically resolve a single `Fca` concept name:
    1. Reuse any Di-Cosmo-isomorphic existing structure in `existing`.
    2. Match compound noun from `glossary`.
    3. Synthesize PascalCase compound from predicate and carrier stems.
    4. Skip cleanly with `.skippedCollision` on incompatible collision (zero `_1` numbering). -/
def resolveConceptName (existing : List ExistingStructSig)
    (existingDeclNames : Std.HashSet Lean.Name) (glossary : List GlossaryEntry)
    (targetNamespace : Lean.Name) (spec : ConceptNameSpec) : ResolvedConceptName :=
  match findIsomorphicStruct existing spec.fields with
  | some matched =>
    { conceptIndex := spec.conceptIndex
      outcome := .resolved matched.structName .reusedExisting
        (NonEmptyText.ofOr "reused existing structure"
          s!"reused Di-Cosmo-isomorphic structure '{matched.structName}'") }
  | none =>
    let (tok, origin) := chooseCandidateToken glossary spec
    let fullName := qualifyName targetNamespace tok.raw
    if existingDeclNames.contains fullName then
      { conceptIndex := spec.conceptIndex
        outcome := .skippedCollision fullName
          (NonEmptyText.ofOr "collision"
            s!"incompatible name collision on '{fullName}'; skipped without gensym suffix") }
    else
      { conceptIndex := spec.conceptIndex
        outcome := .resolved fullName origin
          (NonEmptyText.ofOr "resolved" s!"resolved concept name '{fullName}'") }

/-- Reuse of a Di-Cosmo-isomorphic existing structure always takes precedence over glossary
    lookup, synthesis, and collision skipping. -/
theorem resolveConceptName_reuse_precedence (existing : List ExistingStructSig)
    (existingDeclNames : Std.HashSet Lean.Name) (glossary : List GlossaryEntry)
    (targetNamespace : Lean.Name) (spec : ConceptNameSpec) (matched : ExistingStructSig)
    (hFound : findIsomorphicStruct existing spec.fields = some matched) :
    ∃ detail, (resolveConceptName existing existingDeclNames glossary targetNamespace spec).outcome =
      .resolved matched.structName .reusedExisting detail := by
  unfold resolveConceptName
  rw [hFound]
  exact ⟨_, rfl⟩

/-- An incompatible collision on the chosen name returns `.skippedCollision` directly —
    never synthesizes a `_1`, `_2`, ... gensym suffix. -/
theorem resolveConceptName_collision_skips (existing : List ExistingStructSig)
    (existingDeclNames : Std.HashSet Lean.Name) (glossary : List GlossaryEntry)
    (targetNamespace : Lean.Name) (spec : ConceptNameSpec)
    (hNoReuse : findIsomorphicStruct existing spec.fields = none)
    (hHit : existingDeclNames.contains
      (qualifyName targetNamespace (chooseCandidateToken glossary spec).1.raw) = true) :
    ∃ detail, (resolveConceptName existing existingDeclNames glossary targetNamespace spec).outcome =
      .skippedCollision
        (qualifyName targetNamespace (chooseCandidateToken glossary spec).1.raw) detail := by
  unfold resolveConceptName
  rw [hNoReuse]
  simp only [hHit, ite_true]
  exact ⟨_, rfl⟩

/-- No non-reused name returned by `resolveConceptName` ever carries a numeric `_<digits>`
    or `.num` gensym suffix. -/
theorem resolveConceptName_no_gensym_on_non_reuse (existing : List ExistingStructSig)
    (existingDeclNames : Std.HashSet Lean.Name) (glossary : List GlossaryEntry)
    (targetNamespace : Lean.Name) (spec : ConceptNameSpec)
    (nm : Lean.Name) (origin : NameOrigin) (detail : NonEmptyText)
    (hRes : (resolveConceptName existing existingDeclNames glossary targetNamespace spec).outcome =
      .resolved nm origin detail)
    (hNonReuse : origin ≠ .reusedExisting) :
    hasNumericGensymSuffixName nm = false := by
  unfold resolveConceptName at hRes
  cases hFind : findIsomorphicStruct existing spec.fields with
  | some matched =>
    rw [hFind] at hRes
    cases hRes
    exact absurd rfl hNonReuse
  | none =>
    rw [hFind] at hRes
    dsimp only at hRes
    split at hRes
    · cases hRes
    · cases hRes
      exact qualifyName_no_gensym targetNamespace
        (chooseCandidateToken_no_underscore glossary spec)

/-- Resolve a list of concepts deterministically, claiming each newly emitted name so two
    distinct concepts that collide on the same name emit `.skippedCollision` instead of
    numbering (`_1`, `_2`). -/
def resolveConceptNames (existing : List ExistingStructSig)
    (existingDeclNames : Std.HashSet Lean.Name) (glossary : List GlossaryEntry)
    (targetNamespace : Lean.Name) (specs : List ConceptNameSpec) : List ResolvedConceptName :=
  let rec go (claimed : Std.HashSet Lean.Name) :
      List ConceptNameSpec → List ResolvedConceptName
    | [] => []
    | spec :: rest =>
      let res := resolveConceptName existing claimed glossary targetNamespace spec
      let claimed' :=
        match res.outcome with
        | .resolved nm .fromGlossary _ => claimed.insert nm
        | .resolved nm .synthesizedPascal _ => claimed.insert nm
        | .resolved _ .reusedExisting _ => claimed
        | .skippedCollision _ _ => claimed
      res :: go claimed' rest
  go existingDeclNames specs

@[simp] theorem resolveConceptNames_length (existing : List ExistingStructSig)
    (existingDeclNames : Std.HashSet Lean.Name) (glossary : List GlossaryEntry)
    (targetNamespace : Lean.Name) (specs : List ConceptNameSpec) :
    (resolveConceptNames existing existingDeclNames glossary targetNamespace specs).length =
      specs.length := by
  unfold resolveConceptNames
  suffices h : ∀ (claimed : Std.HashSet Lean.Name) (xs : List ConceptNameSpec),
      (resolveConceptNames.go existing glossary targetNamespace claimed xs).length = xs.length from
    h existingDeclNames specs
  intro claimed xs
  induction xs generalizing claimed with
  | nil => rfl
  | cons _ rest ih =>
    simp only [resolveConceptNames.go, List.length_cons, ih]

end AspergillusV2.Temper.Naming
