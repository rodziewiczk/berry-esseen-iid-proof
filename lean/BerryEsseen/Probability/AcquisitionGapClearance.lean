module

public import BerryEsseen.Probability.AcquisitionCentralGap

/-!
# How far the central gap extends on each side

Write the actual central gap as (-A,B) and the half absolute mean as m.
Its charge is m(A+B)^2. All outer charges together are at most
ρ-m(A²+B²), so J-ρ ≤ 2mAB. The one-sided second moments give
2mB ≤ 1+β and 2mA ≤ 1-β. Thus the same excess charge forces both a
left and a right clearance. The signed grid retains the two different
denominators when comparing proposed distances to the actual charge.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- Excess charge controls the distances to both endpoints. No quantitative
defect, optimizer assumption or finiteness of the number of gaps is needed. -/
theorem StandardizedLaw.central_gap_excess_le_endpoints {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (s : BoundedSupportGap P) (hL : s.left < 0) (hR : 0 < s.right) :
    supportGapJ P-thirdAbsoluteMoment P ≤ 2*halfAbsMean P*(-s.left)*s.right ∧
    supportGapJ P-thirdAbsoluteMoment P ≤ (-s.left)*(1+signedSecondMoment P) ∧
    supportGapJ P-thirdAbsoluteMoment P ≤ s.right*(1-signedSecondMoment P) := by
  let A := -s.left
  let B := s.right
  have hA : 0 ≤ A := neg_nonneg.mpr hL.le
  have hB : 0 ≤ B := hR.le
  have hgap : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A ∨ B ≤ x :=
    measure_Ioo_eq_zero_iff_ae_le_or_ge.mp (by simpa [A,B] using s.measure_gap)
  obtain ⟨hp,hn,_⟩ := hP.central_gap_moment_bounds hA hB hgap
  have he := ((boundedSupportGaps P).central_remainder_bounds hP (fun i => i.left_lt_right)
    s hL hR).2
  change supportGapJ P - halfAbsMean P*(A+B)^2 ≤
    (centralTPos P B-2*B*centralRPos P B)+(centralTNeg P A-2*A*centralRNeg P A) at he
  have hnonp : 0 ≤ 2*B*centralRPos P B := by positivity
  have hnonn : 0 ≤ 2*A*centralRNeg P A := by positivity
  unfold centralTPos centralTNeg at he
  have hprod : supportGapJ P-thirdAbsoluteMoment P ≤ 2*halfAbsMean P*A*B := by
    linarith only [he,hnonp,hnonn,posThirdMoment_add_negThirdMoment hP]
  unfold centralRPos at hp
  unfold centralRNeg at hn
  rw [posSecondMoment_eq hP] at hp
  rw [negSecondMoment_eq hP] at hn
  have hplus : 2*halfAbsMean P*B ≤ 1+signedSecondMoment P := by linarith only [hp]
  have hminus : 2*halfAbsMean P*A ≤ 1-signedSecondMoment P := by linarith only [hn]
  refine ⟨hprod,?_,?_⟩
  · change _ ≤ A*(1+_)
    linarith only [hprod,mul_le_mul_of_nonneg_left hplus hA]
  · change _ ≤ B*(1-_)
    linarith only [hprod,mul_le_mul_of_nonneg_left hminus hB]

namespace AcquisitionClearance

/-- The lower summand index at each checked clearance. -/
def floor (t : Fin 4) : ℕ := ![43,100,250,700] t
/-- Symmetric radius inside the actual central gap. -/
def radius (t : Fin 4) : ℚ := ![7/100,21/50,1/2,27/50] t
private def intercept (t : Fin 4) : ℚ := if t = 0 then 3 else 2

open AcquisitionSignedGrid
private def valid (t : Fin 4) (i : Fin 17) (j k : Fin 4) : Prop :=
  let l := lo i
  let u := hi i
  let d := betaCap u
  let b := left d j
  let B := right d j
  let g := left u k
  let G := right u k
  let budget := intercept t + qCap l u b B g G
  let scale := (floor t:ℚ)*(997/2500)/6
  let base := (3162/1000)*l-G
  budget < scale*(base-3*radius t*(1+B)) ∧ budget < scale*(base-3*radius t*(1-b))

private instance (t : Fin 4) (i : Fin 17) (j k : Fin 4) : Decidable (valid t i j k) := by
  unfold valid
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ (t : Fin 4) (i : Fin 17) (j k : Fin 4), valid t i j k := by
  decide +kernel

private theorem lower_of_cell {D ρ γ J l G β B δ A T : ℝ}
    (h : T*D < T*((3162/1000)*l-G-3*δ*(1+B))) (hT : 0 ≤ T)
    (hid : D = (3+Real.sqrt 10)*ρ-γ-3*J) (hσ : (3162/1000)*ρ ≤ Real.sqrt 10*ρ)
    (hl : l ≤ ρ) (hg : γ ≤ G) (hβ : β ≤ B) (hδ : 0 ≤ δ) (hpos : 0 ≤ 1+β)
    (he : J-ρ ≤ A*(1+β)) : δ < A := by
  have hraw := lt_of_mul_lt_mul_left h hT
  have hdel := mul_le_mul_of_nonneg_left hβ hδ
  have hprice : δ*(1+β) < A*(1+β) := by
    linarith only [hraw,hid,hσ,hl,hg,hdel,he]
  exact lt_of_mul_lt_mul_right hprice hpos

end AcquisitionClearance

open AcquisitionSignedGrid AcquisitionClearance in
/-- The actual gap strictly contains the symmetric interval of radius
0.07 at 43, 0.42 at 100, 0.50 at 250 and 0.54 at 700. Each estimate
holds at every larger index under the weak-induction hypotheses. -/
theorem initialOptimizer_central_gap_clearance
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (n : ℕ) (t : Fin 4)
    (hn : AcquisitionClearance.floor t ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hpred : optimalConstant (n-1) ≤ esseenConstant) (hC : esseenConstant ≤ optimalConstant n) :
    ∃! s : BoundedSupportGap P, s.left < -(radius t:ℝ) ∧ (radius t:ℝ) < s.right := by
  have h43t : 43 ≤ AcquisitionClearance.floor t := by fin_cases t <;> decide
  have h43 := h43t.trans hn
  have hδq : ∀ j : Fin 4, 0 ≤ radius j := by decide +kernel
  have hδ : 0 ≤ (radius t:ℝ) := by exact_mod_cast hδq t
  obtain ⟨s,hs,hunique⟩ := initialOptimizer_central_gap hP n h43 H hmax hpred hC
  obtain ⟨_,heL,heR⟩ := hP.central_gap_excess_le_endpoints s hs.1 hs.2
  obtain ⟨hr,_,_,hm,_,_,hc,_⟩ := initial_optimizer_bounds hP n h43 H hmax hpred hC
  have hS := (initial_ae_abs_lt_of_pred_sharp hP n h43 H hmax hr.le hpred hC).mono fun _ hx => hx.le
  have hS4 := hS.mono fun _ hx => hx.trans (by norm_num : (96/25:ℝ) ≤ 4)
  have hM := hm.trans (by norm_num : (303147/54250:ℝ) ≤ 6)
  have hf : |fourierRemainderE P n H| ≤ (intercept t:ℝ)+(1/4)*|H| := by
    have widen (K : ℝ) (h : |fourierRemainderE P n H| ≤ K+(2/9)*|H|) :
        |fourierRemainderE P n H| ≤ K+(1/4)*|H| :=
      h.trans (add_le_add (le_refl K) (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg H)))
    by_cases ht : t=0
    · simpa [intercept,ht] using widen 3 (hP.acquisition_fourier_le_three h43 H hS4 hM hr.le)
    · have h100 : 100 ≤ AcquisitionClearance.floor t := by
        fin_cases t <;> first | contradiction | decide
      simpa [intercept,ht] using widen 2 (hP.acquisition_fourier_le_two (h100.trans hn) H hS4 hM hr.le)
  obtain ⟨i,j,k,hrho,hbeta,hgamma,hbudget⟩ := hP.acquisition_grid_cell n H _ hS hr
    ⟨certConstCE_lower.le.trans hC,hc.le⟩ hf
  let l := lo i
  let u := hi i
  let d := betaCap u
  let b := left d j
  let B := right d j
  let G := right u k
  let U := qCap l u b B (left u k) G
  let T : ℝ := (AcquisitionClearance.floor t:ℝ)*(997/2500)/6
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hp := initialOptimizer_defect_price_le_remainder hP n h43 H hmax hpred hC
  have hfloor : (AcquisitionClearance.floor t:ℝ) ≤ n := by exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_right hfloor hP.supportGapDefect_nonneg
  have hlow : T*supportGapDefect P ≤ (intercept t:ℝ)+(U:ℝ) := by
    change _ ≤ (intercept t:ℝ)+(U:ℝ) at hbudget
    dsimp only [T]
    linarith only [hbudget,hp,hmul]
  have hσ := mul_le_mul_of_nonneg_right
    (Real.le_sqrt_of_sq_le (by norm_num) : (3162/1000:ℝ) ≤ Real.sqrt 10) hP.thirdAbsoluteMoment_pos.le
  have hid : supportGapDefect P = (3+Real.sqrt 10)*thirdAbsoluteMoment P -
      thirdSignedMoment P-3*supportGapJ P := rfl
  obtain ⟨qL,qR⟩ := checked t i j k
  have hL : (intercept t:ℝ)+(U:ℝ) < T*((3162/1000)*(l:ℝ)-(G:ℝ)-3*(radius t:ℝ)*(1+(B:ℝ))) := by
    simpa [U,T,l,u,d,b,B,G] using (Rat.cast_lt (K := ℝ)).mpr qL
  have hR : (intercept t:ℝ)+(U:ℝ) < T*((3162/1000)*(l:ℝ)-(G:ℝ)-3*(radius t:ℝ)*(1+(-(b:ℝ)))) := by
    simpa [U,T,l,u,d,b,B,G,sub_eq_add_neg] using (Rat.cast_lt (K := ℝ)).mpr qR
  obtain ⟨hβl,hβu⟩ := abs_lt.mp hP.abs_signedSecondMoment_lt_one
  have hSL := lower_of_cell (hlow.trans_lt hL) hT hid hσ hrho.1 hgamma.2 hbeta.2 hδ
    (by linarith only [hβl]) heL
  have hSR := lower_of_cell (hlow.trans_lt hR) hT hid hσ hrho.1 hgamma.2 (neg_le_neg hbeta.1) hδ
    (by linarith only [hβu]) (by simpa only [sub_eq_add_neg] using heR)
  exact ⟨s,⟨by linarith only [hSL],hSR⟩,fun s' h => hunique s' ⟨by linarith only [h.1,hδ],hδ.trans_lt h.2⟩⟩

open AcquisitionClearance in
/-- The closed interval also has zero mass because its endpoints lie
strictly inside the support gap. -/
theorem initialOptimizer_closed_interval_null
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (n : ℕ) (t : Fin 4)
    (hn : AcquisitionClearance.floor t ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hpred : optimalConstant (n-1) ≤ esseenConstant) (hC : esseenConstant ≤ optimalConstant n) :
    (P : Measure ℝ) (Icc (-(radius t:ℝ)) (radius t:ℝ)) = 0 := by
  obtain ⟨s,hs,_⟩ := initialOptimizer_central_gap_clearance hP n t hn H hmax hpred hC
  apply measure_mono_null _ s.measure_gap
  exact fun _ hx => ⟨hs.1.trans_le hx.1,hx.2.trans_lt hs.2⟩

end BerryEsseen
