namespace FixtureBad

theorem badRepeated (x : Nat) (h1 : x > 0) (_h2 : x > 0) : x > 0 :=
  h1

theorem badVariant (x : Nat) (h1 : x > 0) (_h2 : 0 < x) : x > 0 :=
  h1

theorem badLoose (x _y : Nat) (_h : _y > 0) : x = x :=
  rfl

def Reachable.stateOk (x : Nat) : Prop := x > 0

theorem badLooseProj (x : Nat) (_h : Reachable.stateOk x) : x ≥ 0 :=
  Nat.zero_le x

abbrev PosAlias (x : Nat) : Prop := x > 0

theorem badAlias (x : Nat) (_h : PosAlias x) : x ≥ 0 :=
  Nat.zero_le x

inductive Base.Op where
  | inc
  | dec

def Base.apply (op : Base.Op) (x : Nat) : Nat :=
  match op with
  | .inc => x + 1
  | .dec => x

theorem Base.apply_inc (x : Nat) : Base.apply .inc x = x + 1 := rfl

theorem High.badLayerUnfold (x : Nat) : Base.apply .inc x = x + 1 := by
  unfold Base.apply
  rfl

theorem High.goodLayerRewrite (x : Nat) : Base.apply .inc x = x + 1 := by
  rw [Base.apply_inc]

theorem Excluded.ignored_repeated (x : Nat) (h1 : x > 0) (_h2 : x > 0) : x > 0 :=
  h1

structure Domain.BadPrimitives where
  name : String
  retries : Nat
  enabled : Bool
  reason : Option String

structure Wire.AllowedEdge where
  raw : String

end FixtureBad
