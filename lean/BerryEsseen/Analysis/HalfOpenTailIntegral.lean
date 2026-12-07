module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrating a half-open tail on a finite interval

Fubini converts the integral of the tails `[t,v)` into a weighted integral on
`[u,v)`. No continuity of the measure and no moment hypotheses are needed.
The upper endpoint remains excluded on the measure side.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace BerryEsseen

theorem antitone_measureReal_Ico_right (ν : Measure ℝ) [IsFiniteMeasure ν] (v : ℝ) :
    Antitone (fun t : ℝ => ν.real (Ico t v)) := by
  intro a b hab
  exact measureReal_mono (fun _ hx => ⟨hab.trans hx.1, hx.2⟩)

theorem intervalIntegrable_measureReal_Ico_right (ν : Measure ℝ) [IsFiniteMeasure ν]
    (u v : ℝ) : IntervalIntegrable (fun t : ℝ => ν.real (Ico t v)) volume u v :=
  (antitone_measureReal_Ico_right ν v).intervalIntegrable

/-- The weight is integrable even for a law without a finite first moment,
because the half-open interval is bounded. -/
theorem integrableOn_sub_left_Ico (ν : Measure ℝ) [IsFiniteMeasure ν] (u v : ℝ) :
    IntegrableOn (fun s : ℝ => s - u) (Ico u v) ν := by
  apply Integrable.mono' (integrable_const (|v - u|))
    ((measurable_id.sub measurable_const).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
  change |s - u| ≤ |v - u|
  rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
  exact (sub_le_sub_right hs.2.le u).trans (le_abs_self _)

/-- Half-open tail Fubini, with the atom at the upper endpoint excluded. -/
theorem integral_measureReal_Ico_right (ν : Measure ℝ) [IsFiniteMeasure ν]
    {u v : ℝ} (huv : u ≤ v) :
    (∫ t in u..v, ν.real (Ico t v)) = ∫ s in Ico u v, s - u ∂ν := by
  let K : ℝ × ℝ → ℝ := fun p => if p.1 ≤ p.2 then 1 else 0
  have hKm : Measurable K :=
    measurable_const.ite (measurableSet_le measurable_fst measurable_snd) measurable_const
  have hKi : Integrable K ((volume.restrict (Ioc u v)).prod (ν.restrict (Ico u v))) := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) hKm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by dsimp [K]; split <;> norm_num
  have hright (t : ℝ) (ht : t ∈ Ioc u v) :
      (∫ s, K (t,s) ∂ν.restrict (Ico u v)) = ν.real (Ico t v) := by
    change (∫ s, (Ici t).indicator (fun _ => (1 : ℝ)) s ∂ν.restrict (Ico u v)) = _
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply measurableSet_Ici]
    congr 1
    ext s
    simp only [mem_inter_iff, mem_Ici, mem_Ico]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, ht.1.le.trans h.1, h.2⟩
  have hleft (s : ℝ) (hs : s ∈ Ico u v) :
      (∫ t, K (t,s) ∂volume.restrict (Ioc u v)) = s - u := by
    change (∫ t, (Iic s).indicator (fun _ => (1 : ℝ)) t ∂volume.restrict (Ioc u v)) = _
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply measurableSet_Iic]
    have hset : Iic s ∩ Ioc u v = Ioc u s := by
      ext t
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · exact fun h => ⟨h.2.1, h.1⟩
      · exact fun h => ⟨h.2, h.1, h.2.trans hs.2.le⟩
    rw [hset]
    simp [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hs.1)]
  rw [intervalIntegral.integral_of_le huv]
  calc
    (∫ t in Ioc u v, ν.real (Ico t v)) =
        ∫ t, ∫ s, K (t,s) ∂ν.restrict (Ico u v) ∂volume.restrict (Ioc u v) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (hright t ht).symm
    _ = ∫ s, ∫ t, K (t,s) ∂volume.restrict (Ioc u v) ∂ν.restrict (Ico u v) :=
      integral_integral_swap hKi
    _ = ∫ s in Ico u v, s - u ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
      exact hleft s hs

end BerryEsseen
