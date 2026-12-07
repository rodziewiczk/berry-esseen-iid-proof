module

public import integration.StripTriangle
public import Sharp.PhysicalCountDomain

/-! Interpret the rational parent of a fixed-index count cover on the
original optimizer. The last two contact cuts are checked before using
their radii to bound the absolute support of the normalized noises. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set Sharp.Fifteen Sharp.IidCounts Sharp.ConservationBudget
namespace Sharp.ClusterSide

variable {idx : StripIndex}

def RefinementState.finalRays (v : RefinementState) (idx : StripIndex) (ray : RefinementRadii) : Bool :=
  let R := max v.leftRadius v.rightRadius
  let H := max v.bounds.minus v.bounds.plus
  FixedIndex.keepRadius idx.ray idx.cap false v.moments.rho.hi (-v.moments.beta.lo) H R ray.left &&
    FixedIndex.keepRadius idx.ray idx.cap true v.moments.rho.hi v.moments.beta.hi H R ray.right

theorem RefinementState.Contains.final_support {t : StripProblem idx} {P : ProbabilityMeasure ℝ} {H : ℝ}
    {g : BoundedSupportGap P} (problem : t.At H g) {v : RefinementState} (physical : v.Contains g H)
    {r : RefinementRadii} (tested : v.finalRays idx r) : SignRadii P r.left r.right := by
  let R := max v.leftRadius v.rightRadius
  have zero : 0 ≤ R := physical.radii.left_nonneg.trans (le_max_left _ _)
  have bounded := physical.radii.global
  have common : SignRadii P R R := ⟨zero,zero,bounded.mono (fun _ hx _ => hx),bounded.mono (fun _ hx _ => hx)⟩
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp tested
  exact problem.first.refine_support idx.valid problem.upper problem.failure common (v.bounds.abs_le physical.bounds)
    physical.moments.1.2 physical.moments.2.1 left right

def parentCheck (d : CountDomain) (s : StripData) (a : Geometry) (v : RefinementState) (r : RefinementRadii)
    (idx : StripIndex := index15) : Bool :=
  let ell := s.gapFloor a
  let c := s.prices a
  let inward := s.inward a
  v.finalRays idx r && decide (0 < ell ∧ (s.next a).theta < 1 ∧ 0 < s.defect-c.base ∧
    d.probability = s.p ∧ d.threshold.lo ≤ -v.bounds.minus ∧ v.bounds.plus ≤ d.threshold.hi ∧
    d.momentFloor ≤ v.moments.rho.lo ∧ s.available a idx.n/c.negative ≤ d.lowerNoise ∧
    s.available a idx.n/c.positive ≤ d.upperNoise ∧ max d.lowerNoise d.upperNoise ≤ d.noise ∧
    d.separation ≤ 1-inward ∧ max inward (r.left/ell-s.p.lo) ≤ d.outwardLeft ∧
    max inward (r.right/ell-(1-s.p.hi)) ≤ d.outwardRight)

abbrev PhysicalCountDomain (d : CountDomain) (P : ProbabilityMeasure ℝ) (H : ℝ) := d.Realizes 15 P H

theorem FinalGeometry.parent {t : StripProblem idx} {P : ProbabilityMeasure ℝ} {H : ℝ}
    {g : BoundedSupportGap P} (problem : t.At H g) {s : StripData} {a : Geometry}
    (final : FinalGeometry g s a) {v : RefinementState} (actual : v.Contains g H)
    {d : CountDomain} {r : RefinementRadii} (checked : parentCheck d s a v r idx) :
    d.Realizes idx.n P H := by
  obtain ⟨rays,spec⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨ell0,cap,rem,prob,lo,hi,rho,lower,upper,total,separation,left,right⟩ := of_decide_eq_true spec
  have law := problem.first.law
  have mass : s.p.Contains (p P) := by simpa only [p,probMeasure_coe_eq_measureReal] using final.original.mass
  obtain ⟨ln,lp,_,_,triangle,amount⟩ := final.triangle (n:=idx.n) (Nat.lt_trans (by decide : 0 < 2) idx.large) law cap rem lower upper
  have rad := actual.final_support problem rays
  have noise := sign_noise_intervals law rad g problem.gapLeft problem.gapRight
  let a₀ := negNormInward P (-g.left)
  let a₁ := posNormInward P g.right
  obtain ⟨dn,dp,_⟩ := law.supportGapDefect_ge_joint_and_simultaneous g problem.gapLeft problem.gapRight
  have n0 : 0 ≤ a₀ := div_nonneg dn (gap_pos law).le
  have p0 : 0 ≤ a₁ := div_nonneg dp (gap_pos law).le
  have inward := final.inward
  change a₀+a₁ ≤ _ at inward
  have ell := (final.scale law cap).2.2
  have pos : (0:ℝ) < s.gapFloor a := by exact_mod_cast ell0
  have minus := div_le_div_of_nonneg_left ((Rat.cast_nonneg (K:=ℝ)).mpr rad.left_nonneg) pos ell
  have plus := div_le_div_of_nonneg_left ((Rat.cast_nonneg (K:=ℝ)).mpr rad.right_nonneg) pos ell
  have ml := (Rat.cast_le (K:=ℝ)).mpr left
  have mr := (Rat.cast_le (K:=ℝ)).mpr right
  have sep := (Rat.cast_le (K:=ℝ)).mpr separation
  push_cast at ml mr sep
  refine ⟨prob ▸ mass,⟨?_,actual.bounds.2.2.trans ((Rat.cast_le (K:=ℝ)).mpr hi)⟩,
    ((Rat.cast_le (K:=ℝ)).mpr rho).trans actual.moments.1.1,⟨ln,lp⟩,triangle,?_,
    a₀,a₁,n0,p0,by linarith only [sep,inward],?_,?_⟩
  · have cmp := (Rat.cast_le (K:=ℝ)).mpr lo
    rw [Rat.cast_neg] at cmp
    exact cmp.trans actual.bounds.2.1
  · have bounded := amount.trans ((Rat.cast_le (K:=ℝ)).mpr total)
    unfold lowerAmountAt upperAmountAt at bounded
    unfold totalVariance
    convert bounded using 1
    ring
  · filter_upwards [noise.1] with u hu
    refine ⟨hu.2,abs_le.mpr ⟨?_,?_⟩⟩
    · exact (neg_le_neg ((sub_le_sub minus mass.1).trans ((le_max_right _ _).trans ml))).trans hu.1
    · exact hu.2.trans ((by linarith only [p0,inward] : a₀ ≤ (s.inward a:ℝ)).trans ((le_max_left _ _).trans ml))
  · filter_upwards [noise.2] with u hu
    refine ⟨hu.1,abs_le.mpr ⟨?_,?_⟩⟩
    · exact (neg_le_neg ((by linarith only [n0,inward] : a₁ ≤ (s.inward a:ℝ)).trans ((le_max_left _ _).trans mr))).trans hu.1
    · exact hu.2.trans ((sub_le_sub plus (sub_le_sub_left mass.2 1)).trans ((le_max_right _ _).trans mr))

theorem PhysicalCountDomain.placement {c : CountCover} (checked : c.check 15) {P : ProbabilityMeasure ℝ}
    {H : ℝ} (law : StandardizedLaw P) (h : PhysicalCountDomain c.domain P H) :
    ∃ slab ∈ c.slabs, ∃ r ∈ slab.rectangles, ∃ u : ℝ,
      0 < r.count ∧ r.count < 15 ∧ r.probability.Contains (p P) ∧ r.phase.Contains u ∧
      (r.count:ℝ)+u = 15*p P+H/gap P ∧ -u/c.domain.separation ∈ Icc (r.witness.val.left:ℝ) r.witness.val.right := by
  exact c.sound checked law h.mass h.threshold h.total

open Lean in
run_cmd
  for thm in #[``StripProblem.At.replay_sound, ``StripProblem.At.geometryExit,
      ``StripProblem.At.momentExit, ``StripProblem.At.budgetExit, ``IidCounts.sign_second,
      ``FinalGeometry.triangle, ``FinalGeometry.parent, ``PhysicalCountDomain.placement] do
    for name in (← collectAxioms thm) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "unexpected axiom in {thm}: {name}"

end Sharp.ClusterSide
