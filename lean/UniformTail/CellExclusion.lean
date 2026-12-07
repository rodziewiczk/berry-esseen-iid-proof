module

public import UniformTail.CellGeometry
public import UniformTail.MeasuredPayment
public import UniformTail.Payment
public import UniformTail.CompareScores
public import UniformTail.TargetScale
public import UniformTail.BernoulliGap

/-! A terminal phase certificate excludes a positive-noise maximizer at its
actual threshold. The cubic and measured-third-moment variants differ only
in how they pay the signed normalization price. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory BerryEsseen Sharp.IidCounts
namespace Sharp.UniformTail.Cell

structure Checked (b : Cell) : Prop extends Geometry b where
  positiveMass : 0 < b.massCertificate.mass
  positiveVariance : 0 < varianceFloor b.domain
  varianceRoot : 0 < RationalRoot.lower (varianceFloor b.domain)
  sampleRoot : 0 < RationalRoot.lower ((b.floor:ℚ)-1)
  payment : (b.witness.credit = 0 ∧ paymentCheck b.floor b.domain b.phase b.witness
    (targetScale b.floor b.domain) b.massCertificate.mass) ∨ b.measuredCheck

theorem noise_margin {b : Cell} (valid : b.Checked)
    {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) {n k : ℕ} (hn : b.floor ≤ n)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (low : esseenConstant ≤ optimalConstant n)
    {H u : ℝ} (box : b.domain.Realizes n P H) (hu : b.phase.Contains u)
    (coord : (k:ℝ)+u = n*p P+H/gap P) :
    let M := Real.sqrt n*binomialMass n k (p P)
    let noise := lowerAmountAt n P+upperAmountAt n P
    Real.sqrt n*(closedCDF (normalizedSumLaw P n) (H/Real.sqrt n) - gaussianCDF (H/Real.sqrt n)) +
      M*noise/10000 ≤ optimalConstant n*thirdAbsoluteMoment P := by
  intro M noise
  have floor := valid.floor
  have pos : 0 < b.floor := by omega
  have npos := pos.trans_le hn
  have off := displacement_contains valid.domain hn valid.noise law box hu coord
  have ⟨_,hk,mass⟩ := b.massCertificate.sound valid.mass hn box.mass off
  obtain ⟨tl,htl,tu,htu,skl,sku,jump⟩ := b.jump valid.toGeometry law hn box hu coord
  let L := lowerAmountAt n P
  let U := upperAmountAt n P
  let price := L*b.witness.lowerCluster.priceAt tl+U*b.witness.upperCluster.priceAt tu
  let E := thirdAbsoluteMoment P-bernoulliMoment (p P*(1-p P))
  have Tpos := (by norm_num : (0:ℝ) ≤ 40972/100000).trans (esseen_enclosure.1.trans low)
  have pay : (normalPrice b.domain b.phase:ℝ)*noise ≤ n*optimalConstant n*E +
      n*M*(price-b.witness.credit) := by
    rcases valid.payment with ⟨zero,checked⟩ | measured
    · have scale := targetScale_sound floor hn previous valid.sampleRoot law box low valid.positiveVariance valid.varianceRoot
      have sep := (of_decide_eq_true valid.phase).1
      have raw := UniformTail.payment pos hn checked law box valid.positiveVariance sep Tpos mass scale htl htu skl sku
      simpa only [zero,Rat.cast_zero,sub_zero] using raw
    · have raw := measured_payment measured pos hn law box off valid.mass valid.positiveMass
        valid.varianceRoot valid.positiveVariance low htl htu
      change _*noise+n*M*(b.witness.credit:ℝ) ≤ n*optimalConstant n*E+n*M*price at raw
      linarith only [raw]
  change _ + binomialMass n k (p P)*(price+noise/10000-b.witness.credit) ≤ _ at jump
  rw [show price+noise/10000-b.witness.credit = price-b.witness.credit+noise/10000 by ring] at jump
  exact compare_scores (Nat.cast_pos.mpr npos) (Real.sqrt_nonneg _) jump (bernoulli_gap law npos hk.le)
    (gaussian_transport pos hn law box off valid.positiveVariance valid.varianceRoot) pay

theorem excludes_noisy_maximizer {b : Cell} (valid : b.Checked)
    {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) {n k : ℕ} (hn : b.floor ≤ n)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (low : esseenConstant ≤ optimalConstant n)
    {H u : ℝ} (box : b.domain.Realizes n P H) (hu : b.phase.Contains u)
    (coord : (k:ℝ)+u = n*p P+H/gap P) (noisy : 0 < lowerAmountAt n P+upperAmountAt n P) :
    Mixture.positiveCdfScore P n (H/Real.sqrt n) < optimalConstant n := by
  have raw := noise_margin valid law hn previous low box hu coord
  have off := displacement_contains valid.domain hn valid.noise law box hu coord
  have lower := (b.massCertificate.sound valid.mass hn box.mass off).2.2
  have mass := ((Rat.cast_pos (K:=ℝ)).mpr valid.positiveMass).trans_le lower
  have strict := div_pos (mul_pos mass noisy) (by norm_num : (0:ℝ) < 10000)
  unfold Mixture.positiveCdfScore
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ law.thirdAbsoluteMoment_pos).mpr
  linarith only [raw,strict]

end Sharp.UniformTail.Cell
#print axioms Sharp.UniformTail.Cell.excludes_noisy_maximizer
