import AspergillusV2.Types.Values
import AspergillusV2.Types.LawfulText

/-!
  Statement / axiom / body invariance certificates (`AspergillusV2.Certificate`).

  Shared by `Temper`, `Mend`, and `Contraction` (`docs/roadmap.md` §2–§4 Phase 2). Ported from
  `lean-mend` (`Spec/Types`, `Spec/Invariant`, `Core/Compare`) onto closed domain types:
  a rewrite is accepted only when every baseline declaration is `DeclOk` in the after
  certificate, i.e. `NoHarm`. `compare` is the executable checker; `compare_eq_nil_iff`
  is its kernel-proved soundness *and* completeness.
-/

namespace AspergillusV2.Certificate

open AspergillusV2.Types.Values

/-- Closed declaration kinds a certificate records. -/
inductive DeclKind where
  | theorem_
  | defn
  | abbrev_
  | opaque_
  | inductive_
  | structure_
  | class_
  | axiom_
  deriving DecidableEq, Repr

/-- A declaration that defines a type: its fields or constructors are its statement and it has no
body. A type's change is a warning, never a breach (`lean-mend` decision D11). -/
def DeclKind.isType : DeclKind → Bool
  | .inductive_ | .structure_ | .class_ => true
  | .theorem_ | .defn | .abbrev_ | .opaque_ | .axiom_ => false

/-- A definition change can change what the target computes. -/
def DeclKind.computes : DeclKind → Bool
  | .defn | .abbrev_ => true
  | .theorem_ | .opaque_ | .inductive_ | .structure_ | .class_ | .axiom_ => false

@[simp] theorem DeclKind.isType_theorem : DeclKind.theorem_.isType = false := rfl
@[simp] theorem DeclKind.isType_defn : DeclKind.defn.isType = false := rfl
@[simp] theorem DeclKind.isType_structure : DeclKind.structure_.isType = true := rfl
@[simp] theorem DeclKind.computes_defn : DeclKind.defn.computes = true := rfl
@[simp] theorem DeclKind.computes_theorem : DeclKind.theorem_.computes = false := rfl

/-- A body hash, absent for declarations with no body region. -/
inductive OptionalHash where
  | absent
  | hash (value : NonEmptyText)
  deriving DecidableEq, Repr

/-- One declaration in a certificate. -/
structure DeclRecord where
  name : NonEmptyText
  module : NonEmptyText
  kind : DeclKind
  /-- Hash of the statement's token sequence, after the alias map. -/
  statementHash : NonEmptyText
  /-- Hash of the body region's text, after the alias map. -/
  bodyHash : OptionalHash
  axioms : List NonEmptyText
  deriving DecidableEq, Repr

/-- One deprecation alias: `oldName` is now `newName`. -/
structure AliasEntry where
  oldName : NonEmptyText
  newName : NonEmptyText
  deriving DecidableEq, Repr

/-- Old name to new name; the first entry of each old name wins. -/
structure AliasMap where
  entries : List AliasEntry
  deriving DecidableEq, Repr

private def renameIn (n : NonEmptyText) : List AliasEntry → NonEmptyText
  | [] => n
  | e :: es => if e.oldName = n then e.newName else renameIn n es

/-- The name a baseline declaration has after the alias map. -/
def AliasMap.rename (m : AliasMap) (n : NonEmptyText) : NonEmptyText :=
  renameIn n m.entries

/-- The alias map that renames nothing. -/
def AliasMap.empty : AliasMap := ⟨[]⟩

@[simp] theorem AliasMap.rename_empty (n : NonEmptyText) : AliasMap.empty.rename n = n := rfl

@[simp] theorem AliasMap.rename_nil (n : NonEmptyText) : (AliasMap.mk []).rename n = n := rfl

@[simp] theorem AliasMap.rename_cons (e : AliasEntry) (es : List AliasEntry) (n : NonEmptyText) :
    (AliasMap.mk (e :: es)).rename n =
      if e.oldName = n then e.newName else (AliasMap.mk es).rename n := rfl

/-- A record of a target's declarations at one point in a run. -/
structure StatementCertificate where
  /-- Modules that build. -/
  built : List NonEmptyText
  /-- Declarations whose statement the tool changed to follow a definition change. -/
  followed : List NonEmptyText
  decls : List DeclRecord
  deriving DecidableEq, Repr

/-- What a card is about. -/
inductive CardKind where
  | violation
  | behavior
  deriving DecidableEq, Repr

inductive JudgmentAnswer where
  | accept
  | reject
  deriving DecidableEq, Repr

/-- A judgment a person made on a card. -/
structure Judgment where
  kind : CardKind
  subject : NonEmptyText
  answer : JudgmentAnswer
  deriving DecidableEq, Repr

/-- A closed card accepts a change of `kind` to `subject`. -/
def accepted (js : List Judgment) (kind : CardKind) (subject : NonEmptyText) : Prop :=
  ∃ j ∈ js, j.kind = kind ∧ j.subject = subject ∧ j.answer = .accept

instance (js : List Judgment) (kind : CardKind) (subject : NonEmptyText) :
    Decidable (accepted js kind subject) := by
  unfold accepted; infer_instance

@[simp] theorem accepted_nil (kind : CardKind) (subject : NonEmptyText) :
    ¬ accepted [] kind subject := by
  simp [accepted]

/-- One baseline declaration is not harmed by the after certificate. -/
def DeclOk (m : AliasMap) (after : StatementCertificate) (js : List Judgment)
    (b : DeclRecord) : Prop :=
  b.kind.isType = false →
  b.module ∈ after.built →
    ∃ a ∈ after.decls,
      a.name = m.rename b.name ∧
      (a.statementHash = b.statementHash ∨ a.name ∈ after.followed) ∧
      (a.axioms = b.axioms ∨ accepted js .violation a.name) ∧
      (b.kind.computes = false ∨ a.bodyHash = b.bodyHash ∨ accepted js .behavior a.name)

instance (m : AliasMap) (after : StatementCertificate) (js : List Judgment) (b : DeclRecord) :
    Decidable (DeclOk m after js b) := by
  unfold DeclOk; infer_instance

/-- **No harm**: every baseline declaration of a module built after the run is `DeclOk`. -/
def NoHarm (m : AliasMap) (base after : StatementCertificate) (js : List Judgment) : Prop :=
  ∀ b ∈ base.decls, DeclOk m after js b

/-- Why a baseline declaration is not `DeclOk`, most serious first. -/
inductive Finding where
  /-- Its module builds but the declaration is gone: never accepted. -/
  | missingDecl (decl : DeclRecord)
  /-- The statement hash differs and was not followed: never accepted. -/
  | statementChanged (decl : DeclRecord)
  /-- The axioms differ and no violation card accepts it. -/
  | axiomsChanged (decl : DeclRecord)
  /-- A definition body changed and no behavior card accepts it. -/
  | bodyChanged (decl : DeclRecord)
  deriving DecidableEq, Repr

def Finding.decl : Finding → DeclRecord
  | .missingDecl d | .statementChanged d | .axiomsChanged d | .bodyChanged d => d

/-- The finding for a declaration that fails `DeclOk`; the order of the tests gives the most
serious reason. -/
def findingFor (m : AliasMap) (after : StatementCertificate) (js : List Judgment)
    (b : DeclRecord) : Finding :=
  match after.decls.find? (fun a => decide (a.name = m.rename b.name)) with
  | none => .missingDecl b
  | some a =>
    if a.statementHash ≠ b.statementHash ∧ a.name ∉ after.followed then .statementChanged b
    else if a.axioms ≠ b.axioms ∧ ¬ accepted js .violation a.name then .axiomsChanged b
    else .bodyChanged b

/-- Every baseline declaration that is not `DeclOk`, with its finding. -/
def compare (m : AliasMap) (base after : StatementCertificate) (js : List Judgment) :
    List Finding :=
  (base.decls.filter (fun b => !decide (DeclOk m after js b))).map (findingFor m after js)

@[simp] theorem compare_nil_base (m : AliasMap) (after : StatementCertificate)
    (js : List Judgment) (built followed : List NonEmptyText) :
    compare m ⟨built, followed, []⟩ after js = [] := rfl

/-- **Soundness and completeness**: `compare` finds nothing exactly when there is no harm. -/
theorem compare_eq_nil_iff (m : AliasMap) (base after : StatementCertificate)
    (js : List Judgment) : compare m base after js = [] ↔ NoHarm m base after js := by
  simp [compare, NoHarm, List.filter_eq_nil_iff]

/-- `compare` is sound: no finding means no harm. -/
theorem compare_nil_implies_noHarm (m : AliasMap) (base after : StatementCertificate)
    (js : List Judgment) (h : compare m base after js = []) : NoHarm m base after js :=
  (compare_eq_nil_iff m base after js).mp h

@[simp] theorem findingFor_decl (m : AliasMap) (after : StatementCertificate)
    (js : List Judgment) (b : DeclRecord) : (findingFor m after js b).decl = b := by
  unfold findingFor
  split <;> (try split) <;> (try split) <;> rfl

/-- Every finding is about a baseline declaration. -/
theorem decl_mem_of_mem_compare (m : AliasMap) (base after : StatementCertificate)
    (js : List Judgment) (f : Finding) (h : f ∈ compare m base after js) :
    f.decl ∈ base.decls := by
  simp only [compare, List.mem_map, List.mem_filter] at h
  obtain ⟨b, ⟨hb, _⟩, rfl⟩ := h
  simpa using hb

/-- Every certificate does no harm to itself under the empty alias map, whatever the cards. -/
theorem noHarm_refl (c : StatementCertificate) (js : List Judgment) :
    NoHarm AliasMap.empty c c js := by
  intro b hb _ hm
  exact ⟨b, hb, rfl, Or.inl rfl, Or.inl rfl, Or.inr (Or.inl rfl)⟩

@[simp] theorem compare_self (c : StatementCertificate) (js : List Judgment) :
    compare AliasMap.empty c c js = [] :=
  (compare_eq_nil_iff _ _ _ _).mpr (noHarm_refl c js)

end AspergillusV2.Certificate
