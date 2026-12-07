module

public import BerryEsseen.Analysis.CountableGapSums
public import BerryEsseen.Analysis.CountableGapPotential
public import Mathlib.Order.Interval.Set.Disjoint

/-!
# Separating a central gap from the remaining gap charges

These identities retain an actual family of disjoint mass-free intervals.
The convergence premise of the splitting identity is discharged by the
moment-based summability theorem when it is applied to a standardized law.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BerryEsseen

/-- A subfamily selected by a set of indices. -/
def GapFamily.restrict {P : ProbabilityMeasure ℝ} {ι : Type*}
    (G : GapFamily P ι) (s : Set ι) : GapFamily P s where
  u i := G.u i
  v i := G.v i
  le i := G.le i
  pairwise_disjoint := fun _ _ h => G.pairwise_disjoint (fun h' => h (Subtype.ext h'))
  support_gap i := G.support_gap i

/-- A nonempty gap other than the selected gap lies wholly on one side of it. -/
theorem GapFamily.other_gap_side {P : ProbabilityMeasure ℝ} {ι : Type*}
    (G : GapFamily P ι) (hstrict : ∀ i, G.u i < G.v i) {i j : ι} (hij : i ≠ j) :
    G.v i ≤ G.u j ∨ G.v j ≤ G.u i := by
  have hd := Set.Ioo_disjoint_Ioo.mp (G.pairwise_disjoint hij)
  rcases le_total (G.v i) (G.v j) with hv | hv
  · rw [min_eq_left hv, le_max_iff] at hd
    exact Or.inl (hd.resolve_left (not_le.mpr (hstrict i)))
  · rw [min_eq_right hv, le_max_iff] at hd
    exact Or.inr (hd.resolve_right (not_le.mpr (hstrict j)))

/-- Removing the central index removes exactly its charge, with no rearrangement
of a conditionally convergent series. -/
theorem GapFamily.J_eq_charge_add_restrict {P : ProbabilityMeasure ℝ} {ι : Type*}
    (G : GapFamily P ι) (hs : Summable G.charge) (i₀ : ι) :
    G.J = G.charge i₀ + (G.restrict {i | i ≠ i₀}).J := by
  classical
  have heq := (hs.sum_add_tsum_subtype_compl ({i₀} : Finset ι)).symm
  rw [Finset.sum_singleton] at heq
  change (∑' i, G.charge i) = G.charge i₀ + ∑' i : {i // i ≠ i₀}, G.charge i
  refine heq.trans (congrArg (fun z => G.charge i₀ + z) ?_)
  exact tsum_congr_subtype G.charge (fun i => by simp only [Finset.mem_singleton])

/-- Splitting any summable family into two complementary subfamilies. -/
theorem GapFamily.J_restrict_add_compl {P : ProbabilityMeasure ℝ} {ι : Type*}
    (G : GapFamily P ι) (hs : Summable G.charge) (s : Set ι) :
    (G.restrict s).J + (G.restrict sᶜ).J = G.J :=
  hs.tsum_subtype_add_tsum_subtype_compl s

/-- The distinguished zero-crossing gap has the manuscript's central charge. -/
theorem GapFamily.central_charge {P : ProbabilityMeasure ℝ} {ι : Type*}
    (G : GapFamily P ι) (i₀ : ι) (hu : G.u i₀ < 0) (hv : 0 < G.v i₀) :
    G.charge i₀ = halfAbsMean P * (-G.u i₀ + G.v i₀) ^ 2 := by
  have hm := (zeroBiasDensity_eq_halfAbsMean_on_central_gap
    (neg_nonneg.mpr hu.le) hv.le (by simpa using G.support_gap i₀)).1
  change zeroBiasDensity P (G.v i₀) * (G.v i₀ - G.u i₀) ^ 2 = _
  rw [hm]
  congr 1
  ring

/-- Removing a zero-crossing gap leaves nonnegative outer charge, bounded by
the actual positive and negative inward third-moment excesses. -/
theorem GapFamily.central_remainder_bounds {P : ProbabilityMeasure ℝ} {ι : Type*}
    (hP : StandardizedLaw P) (G : GapFamily P ι) (hstrict : ∀ i, G.u i < G.v i)
    (i₀ : ι) (hu : G.u i₀ < 0) (hv : 0 < G.v i₀) :
    0 ≤ G.J - halfAbsMean P * (-G.u i₀ + G.v i₀) ^ 2 ∧
      G.J - halfAbsMean P * (-G.u i₀ + G.v i₀) ^ 2 ≤
        (centralTPos P (G.v i₀) - 2 * G.v i₀ * centralRPos P (G.v i₀)) +
        (centralTNeg P (-G.u i₀) - 2 * (-G.u i₀) * centralRNeg P (-G.u i₀)) := by
  let R := G.restrict {i | i ≠ i₀}
  let s : Set {i // i ≠ i₀} := {i | G.v i₀ ≤ R.u i}
  have hpos : ∀ i : s, G.v i₀ ≤ (R.restrict s).u i := fun i => i.property
  have hneg : ∀ i : ↥(sᶜ), (R.restrict sᶜ).v i ≤ -(-G.u i₀) := by
    intro i
    change G.v i.val.val ≤ -(-G.u i₀)
    have hside := G.other_gap_side hstrict i.val.property
    rcases hside with hleft | hright
    · simpa only [neg_neg] using hleft
    · exact False.elim (i.property hright)
  have hgap : (P : Measure ℝ) (Set.Ioo (-(-G.u i₀)) (G.v i₀)) = 0 := by
    simpa only [neg_neg] using G.support_gap i₀
  have ho := hP.countable_outer_gapJ_bounds (neg_nonneg.mpr hu.le) hv.le hgap
    (R.restrict s) hpos (R.restrict sᶜ) hneg
  have hsplit := R.J_restrict_add_compl (R.summable_charge hP) s
  have hcentral := G.J_eq_charge_add_restrict (G.summable_charge hP) i₀
  rw [G.central_charge i₀ hu hv] at hcentral
  have hR0 := R.J_nonneg hP
  change G.J = halfAbsMean P * (-G.u i₀ + G.v i₀) ^ 2 + R.J at hcentral
  exact ⟨by linarith, by linarith [ho.1, ho.2]⟩

/-- The finite central-gap defect estimate applies to the full infinite gap
sum after its outer-charge premise has been derived, rather than assumed. -/
theorem GapFamily.central_defect_bounds {P : ProbabilityMeasure ℝ} {ι : Type*}
    (hP : StandardizedLaw P) (G : GapFamily P ι) (hstrict : ∀ i, G.u i < G.v i)
    (i₀ : ι) (hu : G.u i₀ < 0) (hv : 0 < G.v i₀) :
    0 ≤ G.defect ∧
      centralTPos P (G.v i₀) + centralTNeg P (-G.u i₀) ≤ G.defect / 2 ∧
      (G.defect ≤ 2 → Real.sqrt (2 - G.defect) ≤ -G.u i₀ + G.v i₀) := by
  have hout := (G.central_remainder_bounds hP hstrict i₀ hu hv).2
  have hgap : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -(-G.u i₀) ∨ G.v i₀ ≤ x :=
    measure_Ioo_eq_zero_iff_ae_le_or_ge.mp (by simpa only [neg_neg] using G.support_gap i₀)
  have h := hP.central_gap_sum_ge_sqrt_two_sub_defect (neg_pos.mpr hu) hv hgap hout
  dsimp only at h
  have heq : (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P -
      3 * (halfAbsMean P * (-G.u i₀ + G.v i₀) ^ 2 +
        (G.J - halfAbsMean P * (-G.u i₀ + G.v i₀) ^ 2)) = G.defect := by
    unfold GapFamily.defect
    ring
  rwa [heq] at h

end BerryEsseen
