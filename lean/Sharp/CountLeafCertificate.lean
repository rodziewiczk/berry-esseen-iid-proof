module

public import Sharp.CountLeafBound
public import Sharp.BinomialReference
public import Sharp.CountLeafPayment
public import Sharp.CountNormalization
public import Lean.Util.CollectAxioms

/-! One certificate for a terminal fixed-count comparison. Its data are
the staircase, two endpoint partitions and a signed Gaussian price. The
conclusion bounds the actual iid CDF at the original attaining threshold. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set Sharp.IidCounts
namespace Sharp

structure CountLeafCertificate (r : CountRectangle) (d : CountDomain) (n : ℕ := 15) where
  profile : Profile
  polynomial : profile.poly = r.witness.val.majorant
  staircase : profile.check
  incoming : (IncomingRow.mk r.count r.probability.hi profile.ratio).check n
  left : List Endpoint
  right : List Endpoint
  leftValid : (r.endpoint d r.phase.lo).chain n r.probability.lo left
  rightValid : (r.endpoint d r.phase.hi).chain n r.probability.lo right
  gaussianPrice : ℚ
  noise : r.checkNoise d n
  curvature : r.checkCurvatureAt d n
  transport : checkVariancePrice (r.displacementAt d n) r.variance.lo (r.varianceMaxWithNoise d n) gaussianPrice n
  prices : r.priceCheck d gaussianPrice n

theorem CountLeafCertificate.sound {n : ℕ} {r : CountRectangle} {d : CountDomain} (cert : CountLeafCertificate r d n)
    (domain : d.check n) {P : ProbabilityMeasure ℝ} {H u : ℝ} (law : StandardizedLaw P)
    (physical : d.Realizes n P H) (mass : r.probability.Contains (p P)) (interval : r.phase.Contains u)
    (coord : (r.count:ℝ)+u = n*p P+H/gap P)
    (phase : -u/(d.separation:ℝ) ∈ Icc (r.witness.val.left:ℝ) r.witness.val.right) :
    closedCDF (normalizedSumLaw P n) (H/Real.sqrt n) - gaussianCDF (H/Real.sqrt n) ≤
      esseenConstant*thirdAbsoluteMoment P/Real.sqrt n := by
  obtain ⟨delta,raw⟩ := r.windowAt_sound domain law physical.mass physical.threshold physical.total mass interval coord
  obtain ⟨kp,kn,pl,ph,_,sep,_,_,pm,_⟩ := of_decide_eq_true cert.curvature
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (kp.trans kn)
  have masses := r.massRangeAt_sound mass pl.le ph.le kp kn
  have massPos := ((Rat.cast_pos (K:=ℝ)).mpr pm).trans_le masses.1
  have ref := r.referenceAt cert.curvature cert.leftValid cert.rightValid mass interval delta
  have transport := r.gaussian_transport hn cert.transport law physical mass coord raw
  apply r.discrepancy cert.noise cert.staircase cert.polynomial cert.incoming law physical mass coord phase
  intro tl htl tu htu eql equ
  have paid := r.payment hn cert.prices law physical mass masses sep htl htu eql equ
  have align : (r.count:ℝ)-n*p P+u = r.count+u-n*p P := by ring
  dsimp only [referenceGain] at ref
  rw [align] at ref
  exact count_normalization hn (Real.sqrt_pos.mpr hn)
    ((le_div_iff₀ massPos).mp ref) transport paid

open Lean in
run_cmd
  for name in (← collectAxioms ``CountLeafCertificate.sound) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains name do
      throwError "unexpected axiom in the fixed-count comparison: {name}"

end Sharp
