module

public import UniformTail.GroupRefinement

/-! Enter a phase cover from a physical support gap. The scaled Fourier
bound pays the same two conditional variances for every n above the
floor. Bounds on the signed support rays give the two noise supports. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory BerryEsseen Sharp.IidCounts Sharp.ClusterSide
namespace Sharp.UniformTail.Group

deriving instance DecidableEq for NoiseBudget

def entranceCheck (group : Group) (s : StripData) (a : Geometry) (A L R : ℚ) : Bool :=
  let d := group.domain
  let inward := s.inward a
  let ell := s.gapFloor a
  group.budget.check group.floor d.lowerNoise d.upperNoise &&
    decide (group.budget = NoiseBudget.ofGeometry s a A ∧ d.probability = s.p ∧
      (s.next a).theta < 1 ∧ 0 < ell ∧ max d.lowerNoise d.upperNoise ≤ d.noise ∧
      d.separation ≤ 1-inward ∧ max inward (L/ell-s.p.lo) ≤ d.outwardLeft ∧
      max inward (R/ell-(1-s.p.hi)) ≤ d.outwardRight)

/-- A scaled defect bound and final geometric bounds suffice to enter a
group at the actual sample size n, even if its data were rounded at 19. -/
theorem enter {group : Group} {s : StripData} {a : Geometry} {A L R : ℚ}
    (checked : group.entranceCheck s a A L R) {n : ℕ} (hn : group.floor ≤ n)
    {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) {g : BoundedSupportGap P}
    (hl : g.left < 0) (hr : 0 < g.right) (geom : FinalGeometry g s a)
    (defect : (n:ℝ)*supportGapDefect P ≤ (A:ℝ)) (radii : SignRadii P L R)
    {H : ℝ} (threshold : group.domain.threshold.Contains H)
    (moment : (group.domain.momentFloor:ℝ) ≤ thirdAbsoluteMoment P) :
    group.domain.Realizes n P H ∧ group.budget.Holds n P := by
  obtain ⟨intercepts,guards⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨prices,prob,cap,ell0,total,sep,left,right⟩ := of_decide_eq_true guards
  have paid : group.budget.Holds n P := prices ▸ NoiseBudget.holds_of_geometry law geom cap defect
  have mass : s.p.Contains (p P) := by simpa only [p,probMeasure_coe_eq_measureReal] using geom.original.mass
  have interior := law.real_positive_weight_mem_Ioo
  change p P ∈ Ioo (0:ℝ) 1 at interior
  have nl : 0 ≤ lowerAmountAt n P := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr interior.2.le))
    (integral_nonneg (fun x => sq_nonneg x))
  have nu : 0 ≤ upperAmountAt n P := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) interior.1.le)
    (integral_nonneg (fun x => sq_nonneg x))
  obtain ⟨_,_,_,lo,hi,_,_⟩ := of_decide_eq_true intercepts
  have triangle := NoiseBudget.triangle hn paid intercepts nl nu
  have sum := noise_total nl nu ((Rat.cast_pos (K:=ℝ)).mpr lo) ((Rat.cast_pos (K:=ℝ)).mpr hi)
    ((Rat.cast_le (K:=ℝ)).mpr ((le_max_left _ _).trans total))
    ((Rat.cast_le (K:=ℝ)).mpr ((le_max_right _ _).trans total)) triangle
  have noise := sign_noise_intervals law radii g hl hr
  let a₀ := negNormInward P (-g.left)
  let a₁ := posNormInward P g.right
  obtain ⟨dn,dp,_⟩ := law.supportGapDefect_ge_joint_and_simultaneous g hl hr
  have n0 : 0 ≤ a₀ := div_nonneg dn (gap_pos law).le
  have p0 : 0 ≤ a₁ := div_nonneg dp (gap_pos law).le
  have inward := geom.inward
  change a₀+a₁ ≤ _ at inward
  have ell := (geom.scale law cap).2.2
  have pos : (0:ℝ) < s.gapFloor a := by exact_mod_cast ell0
  have minus := div_le_div_of_nonneg_left ((Rat.cast_nonneg (K:=ℝ)).mpr radii.left_nonneg) pos ell
  have plus := div_le_div_of_nonneg_left ((Rat.cast_nonneg (K:=ℝ)).mpr radii.right_nonneg) pos ell
  have ml := (Rat.cast_le (K:=ℝ)).mpr left
  have mr := (Rat.cast_le (K:=ℝ)).mpr right
  have sep' := (Rat.cast_le (K:=ℝ)).mpr sep
  push_cast at ml mr sep'
  refine ⟨⟨prob ▸ mass,threshold,moment,⟨lo,hi⟩,triangle,?_,
    a₀,a₁,n0,p0,by linarith only [sep',inward],?_,?_⟩,paid⟩
  · convert sum using 1
    unfold totalVariance lowerAmountAt upperAmountAt
    ring
  · filter_upwards [noise.1] with u hu
    refine ⟨hu.2,abs_le.mpr ⟨?_,?_⟩⟩
    · exact (neg_le_neg ((sub_le_sub minus mass.1).trans ((le_max_right _ _).trans ml))).trans hu.1
    · exact hu.2.trans ((by linarith only [p0,inward] : a₀ ≤ (s.inward a:ℝ)).trans ((le_max_left _ _).trans ml))
  · filter_upwards [noise.2] with u hu
    refine ⟨hu.1,abs_le.mpr ⟨?_,?_⟩⟩
    · exact (neg_le_neg ((by linarith only [n0,inward] : a₁ ≤ (s.inward a:ℝ)).trans ((le_max_left _ _).trans mr))).trans hu.1
    · exact hu.2.trans ((sub_le_sub plus (sub_le_sub_left mass.2 1)).trans ((le_max_right _ _).trans mr))

end Sharp.UniformTail.Group
#print axioms Sharp.UniformTail.Group.enter
