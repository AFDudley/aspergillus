namespace FixtureDecisionBad

theorem badOmega15
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat)
    (h0 : a0 ≤ a1) (h1 : a1 ≤ a2) (h2 : a2 ≤ a3) (h3 : a3 ≤ a4) (h4 : a4 ≤ a5)
    (h5 : a5 ≤ a6) (h6 : a6 ≤ a7) (h7 : a7 ≤ a8) (h8 : a8 ≤ a9) (h9 : a9 ≤ a10)
    (h10 : a10 ≤ a11) (h11 : a11 ≤ a12) (h12 : a12 ≤ a13) (h13 : a13 ≤ a14)
    (_h14 : a0 ≥ 0) : a0 ≤ a14 := by
  omega

theorem badDecideFVar (x : Bool) (_h : x = true) : x = true := by
  decide +revert

theorem badDecideSize :
    (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
     1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
     1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
     1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) = 40 := by
  decide

theorem badDecideKernel : 2 + 2 = 4 := by
  decide +kernel

theorem badNativeDecide : 2 + 2 = 4 := by
  native_decide

end FixtureDecisionBad
