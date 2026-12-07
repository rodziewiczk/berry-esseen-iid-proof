module

public import Mathlib.Basic.Real.Basic
public import Lean.Elab.Tactic.Omega

/-!
# Assembly of the finite base and the induction step

This is an elementary, conditional assembly theorem for the manuscript's
cutoffs. Proposition `j:local:weak-extension` propagates the upper bound from
43 onward. Neither that analytic input nor the finite base through 42 is
established here.
-/

public section

namespace BerryEsseen

/-- Weak propagation from two sharp predecessors suffices at every index from
43 onward, as in Proposition `j:local:weak-extension`. -/
theorem upper_of_base_and_weak_step
    (C : ℕ → ℝ) (c : ℝ)
    (base : ∀ n, 1 ≤ n → n ≤ 42 → C n ≤ c)
    (weakStep : ∀ n, 43 ≤ n → C (n - 1) ≤ c → C (n - 2) ≤ c → C n ≤ c) :
    ∀ n, 1 ≤ n → C n ≤ c := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n ≤ 42
    · exact base n hn hsmall
    · have hlarge : 43 ≤ n := by omega
      exact weakStep n hlarge (ih (n - 1) (by omega) (by omega))
        (ih (n - 2) (by omega) (by omega))

end BerryEsseen
