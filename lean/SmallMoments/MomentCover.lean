module

public import SmallMoments.SkewEnvelope
public import SmallMoments.Witness

@[expose] public section
open MeasureTheory
namespace Sharp.SmallMoments
open BerryEsseen

def Box.contains (b : Box) (g r : ℝ) : Prop :=
  g ∈ Set.Icc (momentUnits b.gLo) (momentUnits b.gHi) ∧
  r ∈ Set.Icc (momentUnits b.rLo) (momentUnits b.rHi)

def Box.subset (a b : Box) : Bool :=
  decide (b.gLo ≤ a.gLo ∧ a.gHi ≤ b.gHi ∧ b.rLo ≤ a.rLo ∧ a.rHi ≤ b.rHi)

theorem Box.contains_of_subset {a b : Box} {g r : ℝ}
    (inside : a.contains g r) (sub : a.subset b = true) : b.contains g r := by
  obtain ⟨hl,hh,rl,rh⟩ := of_decide_eq_true sub
  have mono : Monotone momentUnits := fun _ _ h =>
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
  exact ⟨⟨(mono hl).trans inside.1.1,inside.1.2.trans (mono hh)⟩,
    ⟨(mono rl).trans inside.2.1,inside.2.2.trans (mono rh)⟩⟩

/-- On a skew interval the smallest possible absolute value is reached
at the endpoint nearest zero, or at zero if the interval straddles it. -/
def Box.impossible (b : Box) : Bool :=
  let v := max 0 (max b.gLo (-b.gHi))
  decide ((v^2+2*momentUnit^2)^2 > b.rHi^2*(v^2+4*momentUnit^2))

private theorem ratio_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (a+2)^2/(a+4) ≤ (b+2)^2/(b+4) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab)
    (show 0 ≤ a*b+4*a+4*b+12 by have : 0 ≤ b := ha.trans hab; positivity)]

theorem Box.not_impossible {box : Box} {g r : ℝ} (inside : box.contains g r)
    (hr : 0 ≤ r) (feasible : (g^2+2)^2 ≤ r^2*(g^2+4)) : box.impossible = false := by
  let v := max 0 (max box.gLo (-box.gHi))
  have gLo := inside.1.1
  have gHi := inside.1.2
  have rHi := inside.2.2
  have hv : 0 ≤ momentUnits v := by
    unfold momentUnits
    exact div_nonneg (by exact_mod_cast (le_max_left 0 (max box.gLo (-box.gHi)))) (by norm_num)
  have nearest : momentUnits v ≤ |g| := by
    unfold momentUnits v at *
    push_cast
    rw [← max_div_div_right (by norm_num),← max_div_div_right (by norm_num)]
    exact max_le (by simp)
      (max_le (gLo.trans (le_abs_self g)) (by linarith [neg_le_abs g]))
  have vv : (momentUnits v)^2 ≤ g^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hv nearest 2
  have ratio := ratio_mono (sq_nonneg (momentUnits v)) vv
  have possible : ((momentUnits v)^2+2)^2 ≤ (momentUnits box.rHi)^2*((momentUnits v)^2+4) := by
    apply (div_le_iff₀ (by positivity)).mp
    exact ratio.trans (((div_le_iff₀ (by positivity)).mpr feasible).trans
      (pow_le_pow_left₀ hr rHi 2))
  unfold momentUnits at possible
  change decide ((v^2+2*momentUnit^2)^2 > box.rHi^2*(v^2+4*momentUnit^2)) = false
  apply decide_eq_false
  intro bad
  have rr : ((v:ℝ)^2+2*10000^2)^2 > (box.rHi:ℝ)^2*((v:ℝ)^2+4*10000^2) := by
    exact_mod_cast bad
  linarith only [rr,possible]

end Sharp.SmallMoments
