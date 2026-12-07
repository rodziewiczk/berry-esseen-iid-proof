module

public import Sharp.GapGeometry
public import integration.GapCharge
public import integration.RoundedGap

/-! The geometric part of one feedback iteration of `seed.project`.
Starting only with an upper bound on the actual defect, certify the
probability cut, both tests on the endpoints, and the two improved
bounds on the rounded second moment. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp

theorem MomentCell.feedback_geometry {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (compact : IsCompact (P:Measure ℝ).support) {c : MomentCell} (h : c.Contains P)
    {L R d : ℚ} (rad : SignRadii P L R) (paid : supportGapDefect P ≤ (d:ℝ))
    (left : 0 < (c.innerGap d).left) (right : 0 < (c.innerGap d).right) :
    let g := c.innerGap d
    let weight := c.meanFloor*(g.left+g.right)
    let top := c.rightTop R g
    (g.massRange c.meanBand.hi c.massBand).Contains ((P:Measure ℝ).real (Ioi 0)) ∧
      g.left ≤ c.leftTop L ∧ g.right ≤ top ∧ weight ≤ 1 ∧
      ((weight*g.right^2+(1-weight)*(min g.left g.right)^2-1)/2:ℚ) ≤ supportGapOmega P ∧
      supportGapOmega P ≤ (((weight*top^2+(1-weight)*(max L R)^2-1)/2:ℚ):ℝ) := by
  let g := c.innerGap d
  have opens : 0 < c.gapBase-d := by
    by_contra closed
    simp [innerGap,closed] at left
  have openReal : 0 < Real.sqrt 10*thirdAbsoluteMoment P-thirdSignedMoment P-supportGapDefect P := by
    have small : (0:ℝ) < (c.gapBase:ℝ)-d := by exact_mod_cast opens
    linarith only [c.gapBase_sound law h,paid,small]
  obtain ⟨central,hl,hr,cuts⟩ := GapCharge.central_cuts law openReal
  have gap : ∀ᵐ (x : ℝ) ∂(P:Measure ℝ), x ≤ -(-central.left) ∨ central.right ≤ x :=
    measure_Ioo_eq_zero_iff_ae_le_or_ge.mp (by simpa only [neg_neg] using central.measure_gap)
  have a : 0 < -central.left := neg_pos.mpr hl
  obtain ⟨l,r⟩ := c.innerGap_endpoints law h paid a hr cuts
  have outer : -central.left ≤ (L:ℝ) ∧ central.right ≤ (R:ℝ) :=
    ⟨by linarith only [(rad.on_support central.left_mem).1],(rad.on_support central.right_mem).2⟩
  obtain ⟨_,_,_,_,_,_,neg,pos,_⟩ := law.central_gap_moment_bounds a.le hr.le gap
  obtain ⟨mass,aCap,bCap⟩ := c.gap_geometry law h left right l r outer
    (GapCharge.endpoint_means law a hr gap) ⟨neg,pos⟩
  have top : c.rightTop R g ≤ max L R :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (le_max_right L R))
  have global {y : ℝ} (hy : y ∈ (P:Measure ℝ).support) : |y| ≤ (max L R:ℚ) := by
    rw [Rat.cast_max]
    have limits := rad.on_support hy
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans limits.1,limits.2.trans (le_max_right _ _)⟩
  have m := (c.mean_sound law h).1
  have lr₀ : (0:ℝ) ≤ g.left+g.right := by exact_mod_cast (add_nonneg left.le right.le)
  have weight : (c.meanFloor:ℝ)*((g.left:ℝ)+g.right) ≤ halfAbsMean P*(-central.left+central.right) :=
    mul_le_mul m (add_le_add l r) lr₀ law.halfAbsMean_pos.le
  have energy := RoundedSupport.central_second law compact central hl hr
    (show (0:ℝ) ≤ g.left by exact_mod_cast left.le) (show (0:ℝ) ≤ g.right by exact_mod_cast right.le)
    l r bCap ((Rat.cast_le (K:=ℝ)).mpr top) (fun _ hy => global hy) weight
  have omega := RoundedSupport.second_moment law compact
  dsimp only
  refine ⟨mass,by exact_mod_cast l.trans aCap,by exact_mod_cast r.trans bCap,?_,?_,?_⟩
  · exact_mod_cast energy.1
  · push_cast
    push_cast at energy
    linarith only [energy.2.1,omega]
  · push_cast
    push_cast at energy
    linarith only [energy.2.2,omega]

theorem MomentCell.seed_gap {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {c : MomentCell} (h : c.Contains P) :
    (c.compulsory:ℝ) ≤ supportGapDefect P ∧
      ∀ d : ℚ, supportGapDefect P ≤ (d:ℝ) →
        ∀ᵐ (x : ℝ) ∂(P:Measure ℝ), x ≤ -((c.innerGap d).left:ℝ) ∨ (c.innerGap d).right ≤ x := by
  refine ⟨c.compulsory_sound law h law.supportGapDefect_nonneg (GapCharge.defect_lower law),?_⟩
  intro d paid
  by_cases opens : 0 < c.gapBase-d
  · have gpos : 0 < Real.sqrt 10*thirdAbsoluteMoment P-thirdSignedMoment P-supportGapDefect P := by
      have lower : (0:ℝ) < (c.gapBase:ℝ)-d := by exact_mod_cast opens
      linarith only [c.gapBase_sound law h,lower,paid]
    obtain ⟨g,hl,hr,cuts⟩ := GapCharge.central_cuts law gpos
    obtain ⟨l,r⟩ := c.innerGap_endpoints law h paid (neg_pos.mpr hl) hr cuts
    have gap : ∀ᵐ (x : ℝ) ∂(P:Measure ℝ), x ≤ -(-g.left) ∨ g.right ≤ x :=
      measure_Ioo_eq_zero_iff_ae_le_or_ge.mp (by simpa only [neg_neg] using g.measure_gap)
    filter_upwards [gap] with x side
    rcases side with a | b
    · exact Or.inl (by linarith only [a,l])
    · exact Or.inr (r.trans b)
  · filter_upwards with x
    simpa [MomentCell.innerGap,opens] using le_total x 0

end Sharp
