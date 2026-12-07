module

public import SmallMoments.MeshRow
public import BerryEsseen.Probability.CantelliBound

/-! Elementary CDF bounds and the grid heights used for conditioning. -/

@[expose] public section
open MeasureTheory
namespace Sharp.SmallMoments
open BerryEsseen

noncomputable def threshold (i d : ℤ) : ℝ := (i:ℝ)/d

theorem charged_mono (P : ProbabilityMeasure ℝ) (c : ℝ) (m : ℕ) :
    Monotone (chargedCDF P c m) := by
  intro x y h
  exact sub_le_sub_right (monotone_rawSumCDF P m h) _

theorem zero_draws (P : ProbabilityMeasure ℝ) (c t : ℝ) :
    chargedCDF P c 0 t = if 0 ≤ t then 1 else 0 := by
  unfold chargedCDF rawSumCDF
  by_cases h : 0 ≤ t <;> simp [h]

/-- A global bound for a probability after subtracting the moment charge.
The positive integer quotient rounds the amount subtracted down. -/
def cap (m : ℕ) (c rLo : ℤ) : ℤ := unit-((m:ℤ)*c*rLo/momentUnit)

theorem paid_charge {P : ProbabilityMeasure ℝ} (m : ℕ) {c rLo : ℤ}
    (hc : 0 ≤ c) (hr : momentUnits rLo ≤ thirdAbsoluteMoment P) :
    cdfUnits ((m:ℤ)*c*rLo/momentUnit) ≤ m*cdfUnits c*thirdAbsoluteMoment P := by
  have quot := Int.ediv_mul_le ((m:ℤ)*c*rLo) (by decide : momentUnit ≠ 0)
  have quotR : (((m:ℤ)*c*rLo/momentUnit : ℤ):ℝ)*10000 ≤ (m:ℝ)*(c:ℝ)*(rLo:ℝ) := by
    exact_mod_cast quot
  have hmc : 0 ≤ (m:ℝ)*(c:ℝ) := mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hc)
  have h := mul_le_mul_of_nonneg_left hr hmc
  unfold momentUnits at h
  unfold cdfUnits
  nlinarith only [quotR,h]

theorem cap_sound {P : ProbabilityMeasure ℝ} (m : ℕ) {c rLo : ℤ}
    (hc : 0 ≤ c) (hr : momentUnits rLo ≤ thirdAbsoluteMoment P) (t : ℝ) :
    chargedCDF P (cdfUnits c) m t ≤ cdfUnits (cap m c rLo) := by
  have h := paid_charge m hc hr
  have top := rawSumCDF_le_one P m t
  unfold chargedCDF cap cdfUnits at *
  push_cast
  linarith

/-- This second elementary exit is Cantelli at a negative grid point. -/
def cantelliPass (m : ℕ) (i d c rLo u : ℤ) : Bool :=
  let v := (m:ℤ)*d^2
  decide (i < 0 ∧ unit*v*momentUnit ≤ (u*momentUnit+(m:ℤ)*c*rLo)*(v+i^2))

theorem cantelli_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {m : ℕ} (hm : 0 < m) {i d c rLo u : ℤ} (hd : 0 < d) (hc : 0 ≤ c)
    (hr : momentUnits rLo ≤ thirdAbsoluteMoment P)
    (pass : cantelliPass m i d c rLo u = true) :
    chargedCDF P (cdfUnits c) m (threshold i d) ≤ cdfUnits u := by
  obtain ⟨neg,h⟩ := of_decide_eq_true pass
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hiR : (i:ℝ) < 0 := by exact_mod_cast neg
  have hp := hP.rawSumCDF_le_cantelli_neg hm (show threshold i d ≤ 0 from
    div_nonpos_of_nonpos_of_nonneg hiR.le hdR.le)
  have denom : 0 < (m:ℝ)*d^2+i^2 := by positivity
  have hr' : 800000*((m:ℝ)*d^2)*10000 ≤
      ((u:ℝ)*10000+(m:ℝ)*c*rLo)*((m:ℝ)*d^2+i^2) := by exact_mod_cast h
  have small : (m:ℝ)*d^2/((m:ℝ)*d^2+i^2) ≤ (u:ℝ)/800000+
      (m:ℝ)*cdfUnits c*momentUnits rLo := by
    apply (div_le_iff₀ denom).mpr
    unfold cdfUnits momentUnits
    linarith only [hr']
  have same : (m:ℝ)/((m:ℝ)+(threshold i d)^2) =
      (m:ℝ)*d^2/((m:ℝ)*d^2+i^2) := by
    unfold threshold
    field_simp
  rw [same] at hp
  have move := mul_le_mul_of_nonneg_left hr
    (show 0 ≤ (m:ℝ)*cdfUnits c from mul_nonneg hmR.le (div_nonneg (by exact_mod_cast hc) (by norm_num)))
  unfold chargedCDF
  change _ ≤ (u:ℝ)/800000
  linarith

end Sharp.SmallMoments
