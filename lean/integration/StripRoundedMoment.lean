module

public import integration.StripMomentEnclosure
public import integration.ClusterAllowances

/-! The second moment of the rounded zero-bias variable. At least
1 − e of its mass lies at the positive endpoint of the central gap.
This estimate and the Jensen estimate constrain the same coefficient
in the next conservation inequality. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.ClusterSide

def StripData.omegaBand (s : StripData) (a : Geometry) (b : StripMomentBounds) : RationalRange :=
  let z := s.next a
  let e := s.outerMass a
  let m := b.moments
  let average := ((3+sigmaLower)*m.rho.lo+2*m.gamma.lo-s.defect)/6
  let lower := max ((max 0 average)^2) ((1-e)*z.right^2+e*(min z.left z.right)^2)
  let endpoint := min s.rightRadius (signMean (complement s.p) a.theta).hi
  let radius := max s.leftRadius s.rightRadius
  let upper := min (4*b.fourth/3) (endpoint^2+e*(radius^2-endpoint^2))
  ⟨(lower-1)/2,(upper-1)/2⟩

theorem StripData.omegaBand_sound {s : StripData} {a : Geometry} {b : StripMomentBounds}
    {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (compact : IsCompact (P:Measure ℝ).support)
    {g : BoundedSupportGap P} (gl : g.left < 0) (gr : 0 < g.right) (data : s.Contains P)
    (prior : a.Contains g) (checks : s.roundGuard a) (moments : b.Contains P)
    (outer : 1-halfAbsMean P*(-g.left+g.right) ≤ (s.outerMass a:ℝ)) :
    (s.omegaBand a b).Contains (supportGapOmega P) := by
  let z := s.next a
  let e : ℝ := s.outerMass a
  let endpoint : ℚ := min s.rightRadius (signMean (complement s.p) a.theta).hi
  let radius : ℚ := max s.leftRadius s.rightRadius
  have next := (s.round_sound law gl gr data prior checks).next
  have guard := checks
  simp only [StripData.roundGuard,Bool.and_eq_true,decide_eq_true_eq] at guard
  obtain ⟨l₀,r₀,_,_,_,_,_,_⟩ := of_decide_eq_true guard.1
  have mean := (means_sound law guard.2.1 guard.2.2.1 guard.2.2.2.1 data.mass prior.variance data.mean).2.2
  have disp := (law.supportGapDefect_ge_joint_and_simultaneous g gl gr).2.1
  have top : g.right ≤ (endpoint:ℝ) := by
    dsimp only [endpoint]; rw [Rat.cast_min]
    exact le_min (data.radii.on_support g.right_mem).2 ((sub_nonneg.mp disp).trans mean.2)
  have cap : endpoint ≤ radius := (min_le_left _ _).trans (le_max_right _ _)
  have supp (y : ℝ) (hy : y ∈ (P:Measure ℝ).support) : |y| ≤ (radius:ℝ) := by
    dsimp only [radius]; rw [Rat.cast_max]
    have bounds := data.radii.on_support hy
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans bounds.1,bounds.2.trans (le_max_right _ _)⟩
  have mass : 1-e ≤ halfAbsMean P*(-g.left+g.right) := by dsimp [e]; linarith only [outer]
  have left : 0 ≤ z.left := l₀.trans (le_max_left _ _)
  have right : 0 ≤ z.right := r₀.trans (le_max_left _ _)
  have energy := RoundedSupport.central_second law compact g gl gr
    (show (0:ℝ) ≤ z.left by exact_mod_cast left) (show (0:ℝ) ≤ z.right by exact_mod_cast right)
    next.left next.right top ((Rat.cast_le (K:=ℝ)).mpr cap) supp mass
  have second := RoundedSupport.second_moment law compact
  let avg : ℚ := ((3+sigmaLower)*b.moments.rho.lo+2*b.moments.gamma.lo-s.defect)/6
  have avg_le : (avg:ℝ) ≤ ((3+Real.sqrt 10)*thirdAbsoluteMoment P+2*thirdSignedMoment P-supportGapDefect P)/6 := by
    dsimp only [avg]; push_cast
    linarith only [data.defect,moments.moments.2.2.1,
      mul_le_mul_of_nonneg_left moments.moments.1.1 (by norm_num [sigmaLower] : 0 ≤ 3+(sigmaLower:ℝ)),
      mul_le_mul_of_nonneg_right sigma_bounds.1 law.thirdAbsoluteMoment_pos.le]
  obtain ⟨_,four,jensen⟩ := RoundedSupport.omega_bounds law compact moments.fourth
  have j := jensen _ avg_le
  change (((max ((max 0 avg)^2) ((1-s.outerMass a)*z.right^2+s.outerMass a*(min z.left z.right)^2)-1)/2:ℚ):ℝ) ≤ _ ∧
    _ ≤ (((min (4*b.fourth/3) (endpoint^2+s.outerMass a*(radius^2-endpoint^2))-1)/2:ℚ):ℝ)
  push_cast
  constructor
  · apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    apply (sub_le_iff_le_add).mpr
    apply max_le
    · linarith only [j]
    · dsimp only [e] at energy; linarith only [energy.2.1,second]
  · apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    apply (le_sub_iff_add_le).mpr
    apply le_min
    · linarith only [four]
    · dsimp only [e] at energy; linarith only [energy.2.2,second]

end Sharp.ClusterSide
