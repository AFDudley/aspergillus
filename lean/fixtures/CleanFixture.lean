namespace FixtureClean

def Base.step (x : Nat) : Nat := x + 1

theorem Base.step_eq (x : Nat) : Base.step x = x + 1 := rfl

def High.valid (x : Nat) : Prop := x > 0

theorem High.step_positive (x : Nat) (h : High.valid x) : Base.step x > 1 := by
  rw [Base.step_eq]
  exact Nat.succ_lt_succ h

theorem High.omega_ok (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  omega

theorem High.decide_ok : 2 + 2 = 4 := by
  decide

inductive Domain.Role where
  | oracle
  | worker

structure Domain.TypedRecord where
  role : Domain.Role

structure Wire.RawEdgeRequest where
  rawName : String
  retries : Nat
  enabled : Bool
  note : Option String

end FixtureClean
