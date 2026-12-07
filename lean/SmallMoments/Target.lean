module

public import SmallMoments.Staircase
public import BerryEsseen.Analysis.GaussianTailBounds

/-! Compare a checked staircase to the normal CDF. All target parameters
are rational. The two square-root bounds determine which normal argument
is a lower bound, including at a negative threshold. -/

@[expose] public section
open MeasureTheory
namespace Sharp.SmallMoments
open BerryEsseen

structure Target where
  n : ℕ
  k : ℚ
  rootLo : ℚ
  rootHi : ℚ
  L : ℤ
  H : ℤ
  cap : ℤ
  deriving Repr

namespace Target

def arg (q : Target) (x : ℚ) : ℚ :=
  if 0 ≤ x then x/q.rootHi else x/q.rootLo

def valid (q : Target) : Bool :=
  decide (0 < q.n ∧ 0 < q.k ∧ 0 < q.rootLo ∧ q.rootLo ≤ q.rootHi ∧
    q.rootLo^2 ≤ q.n ∧ (q.n:ℚ) ≤ q.rootHi^2 ∧ q.L < 0 ∧ 0 < q.H ∧
    1 ≤ q.k*q.cap ∧ (q.n:ℚ)/(q.n+(q.L:ℚ)^2) ≤ q.k ∧
    1-gaussianCDFRatLower 6 (q.arg q.H) ≤ q.k)

theorem arg_lower (q : Target) (valid : q.valid = true) (x : ℚ) :
    (q.arg x : ℝ) ≤ (x:ℝ)/Real.sqrt q.n := by
  obtain ⟨hn,_,positive,ordered,squareLo,squareHi,_⟩ := of_decide_eq_true valid
  have hnR : (0:ℝ) < q.n := by exact_mod_cast hn
  have hL : (0:ℝ) < q.rootLo := by exact_mod_cast positive
  have hH : (q.rootLo:ℝ) ≤ q.rootHi := by exact_mod_cast ordered
  have lo : (q.rootLo:ℝ)^2 ≤ q.n := by exact_mod_cast squareLo
  have hi : (q.n:ℝ) ≤ (q.rootHi:ℝ)^2 := by exact_mod_cast squareHi
  have rootpos : 0 < Real.sqrt (q.n:ℝ) := Real.sqrt_pos.mpr hnR
  have rootSq := Real.sq_sqrt hnR.le
  unfold arg
  split_ifs with hx
  · rw [Rat.cast_div]
    exact div_le_div_of_nonneg_left (by exact_mod_cast hx) rootpos (by nlinarith)
  · rw [Rat.cast_div]
    apply (div_le_div_iff₀ hL rootpos).2
    have xneg : (x:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hx)
    exact mul_le_mul_of_nonpos_left (by nlinarith) xneg

/-- Use the smaller of the two remaining moment allowances, even when
the target is tightened after the original cubic rows were found. -/
def allowance (q : Target) (c : ℤ) (box : Box) : ℚ :=
  let v := q.k - (q.n:ℚ)*(c:ℚ)/800000
  min (v*box.rLo/10000) (v*box.rHi/10000)

theorem allowance_le (q : Target) (c : ℤ) (box : Box) {r : ℝ}
    (inside : r ∈ Set.Icc (momentUnits box.rLo) (momentUnits box.rHi)) :
    (q.allowance c box:ℝ) ≤ ((q.k:ℝ)-q.n*cdfUnits c)*r := by
  let v := (q.k:ℝ)-q.n*cdfUnits c
  have identity : (q.allowance c box:ℝ) =
      min (v*momentUnits box.rLo) (v*momentUnits box.rHi) := by
    unfold allowance
    push_cast
    dsimp [v,momentUnits,cdfUnits]
    congr 1 <;> ring
  rw [identity]
  rcases le_total 0 v with h|h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left inside.1 h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left inside.2 h)

end Target
end Sharp.SmallMoments
