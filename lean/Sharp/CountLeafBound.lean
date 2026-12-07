module

public import Sharp.CountLeafNoise

/-! Apply a checked staircase to the very same law and raw threshold
located by strip refinement. The remaining normalization comparison uses
only the binomial mass, the Gaussian CDF and the measured moments. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set Sharp.IidCounts
namespace Sharp

def CountRectangle.Normalization (r : CountRectangle) (n : ℕ) (d : CountDomain)
    (P : ProbabilityMeasure ℝ) (H u : ℝ) : Prop :=
  let c : ℝ := d.separation
  let s := r.witness.val
  let m₀ := conditionalMoment (lowerNoise P (gap P)) c
  let m₁ := conditionalMoment (upperNoise P (gap P)) c
  let π := binomialMass n r.count (p P)
  let F := ∑ j ∈ Finset.range (r.count+1), binomialMass n j (p P)
  ∀ tl ∈ Icc (0:ℝ) 1, ∀ tu ∈ Icc (0:ℝ) 1,
    m₀ 3 = m₀ 2*s.lowerCluster.skewAt tl → m₁ 3 = m₁ 2*s.upperCluster.skewAt tu →
    F + π*(s.allowance (-u/c) -
      (lowerAmountAt n P*s.lowerCluster.priceAt tl + upperAmountAt n P*s.upperCluster.priceAt tu)) ≤
      gaussianCDF (H/Real.sqrt n) + esseenConstant*thirdAbsoluteMoment P/Real.sqrt n

theorem CountRectangle.discrepancy {n : ℕ} {r : CountRectangle} {d : CountDomain} (test : r.checkNoise d n)
    {q : Profile} (profile : q.check) (matchPoly : q.poly = r.witness.val.majorant)
    (incoming : (IncomingRow.mk r.count r.probability.hi q.ratio).check n)
    {P : ProbabilityMeasure ℝ} {H u : ℝ} (law : StandardizedLaw P) (physical : d.Realizes n P H)
    (mass : r.probability.Contains (p P)) (coord : (r.count:ℝ)+u = n*p P+H/gap P)
    (phase : -u/(d.separation:ℝ) ∈ Icc (r.witness.val.left:ℝ) r.witness.val.right)
    (normalization : r.Normalization n d P H u) :
    closedCDF (normalizedSumLaw P n) (H/Real.sqrt n) - gaussianCDF (H/Real.sqrt n) ≤
      esseenConstant*thirdAbsoluteMoment P/Real.sqrt n := by
  obtain ⟨pair,e⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨neg,pos⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨el,eu,ll,uu,_⟩ := of_decide_eq_true e
  have hc : (0:ℝ) < d.separation := (Rat.cast_pos (K:=ℝ)).mpr (of_decide_eq_true pos).2.1
  have sl := Cluster.countWeight_sound neg (RationalRange.complement_mem mass) (lowerNoise P (gap P))
  have su := Cluster.countWeight_sound pos mass (upperNoise P (gap P))
  have hp := law.real_positive_weight_mem_Ioo
  change p P ∈ Ioo (0:ℝ) 1 at hp
  have s₀ : 0 ≤ second (lowerNoise P (gap P)) := integral_nonneg fun x => sq_nonneg x
  have s₁ : 0 ≤ second (upperNoise P (gap P)) := integral_nonneg fun x => sq_nonneg x
  have hl : 0 ≤ lowerAmountAt n P := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hp.2.le)) s₀
  have hu : 0 ≤ upperAmountAt n P := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hp.1.le) s₁
  have al : (0:ℝ) < r.witness.val.lowerCluster.amount := (Rat.cast_pos (K:=ℝ)).mpr (el ▸ physical.intercepts.1)
  have au : (0:ℝ) < r.witness.val.upperCluster.amount := (Rat.cast_pos (K:=ℝ)).mpr (eu ▸ physical.intercepts.2)
  have triangle := physical.triangle
  rw [← el,← eu] at triangle
  have skew := r.skew_support test physical
  obtain ⟨a,b,_,_,gapAB,left,right⟩ := physical.support
  obtain ⟨qlo,qhi,klt⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp incoming).1
  have phi : (r.probability.hi:ℝ) < 1 := by exact_mod_cast (qhi : r.probability.hi < 1)
  apply fixed_jump_discrepancy law (Nat.zero_le r.count |>.trans_lt klt) klt.le hc hp.1 mass.2
    phi coord
    (left.mono fun _ hx => hx.1) (right.mono fun _ hx => hx.1) (by linarith only [gapAB])
    (left.mono fun _ hx => hx.2.trans (le_max_left _ (d.outwardRight:ℝ)))
    (right.mono fun _ hx => hx.2.trans (le_max_right (d.outwardLeft:ℝ) _))
    r.witness.property phase (matchPoly ▸ profile : staircaseCheck r.witness.val.majorant q.ratio q.cuts)
    (fun j hj hn => IncomingRow.endpoint incoming hj hn) ll uu skew.1 skew.2
    (div_nonneg hl al.le) (div_nonneg hu au.le) triangle sl su
  intro tl htl tu htu eql equ
  simpa only [div_mul_cancel₀ _ al.ne',div_mul_cancel₀ _ au.ne',Nat.cast_ofNat] using
    normalization tl htl tu htu eql equ

end Sharp
