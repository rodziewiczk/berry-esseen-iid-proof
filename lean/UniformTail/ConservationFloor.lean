module

public import UniformTail.ScaledConservation
import all integration.FixedIndexQuadratic

/-! The cutoff N is used only for decreasing allowances and the density
lower bound. Corner maximization still concerns the score, moments and
threshold of the same law at n. Every successful pass preserves nD ≤ Nd. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set BerryEsseen Sharp.ConservationBudget
namespace Sharp.UniformTail

theorem density_floor_mono {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) (radius : ℝ) :
    densityFloorAt N radius ≤ densityFloorAt n radius := by
  apply max_le_max_left
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by norm_num))

theorem feedback_mono {x y : ℝ} (order : x ≤ y) (r d : ℝ) :
    feedback x r d ≤ feedback y r d := by
  dsimp only [feedback]
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right order h
  · exact le_rfl

theorem first_bounds {N n : ℕ} (hN : 0 < N) (hn : N ≤ n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (first : FixedIndex.FirstViolation n P H)
    (bad : esseenConstant < optimalConstant n) {scores moments linear omega skew : RationalRange}
    {β offset slope : ℚ} (score : scores.Contains (optimalConstant n)) (cs : 0 ≤ scores.lo)
    (rho : moments.Contains (thirdAbsoluteMoment P)) (rs : 0 ≤ moments.lo)
    (beta : |signedSecondMoment P| ≤ (β:ℝ))
    (hk : linear.Contains (k1Moment P)) (hω : omega.Contains (supportGapOmega P))
    (hγ : skew.Contains (thirdSignedMoment P))
    (fourier : |fourierRemainderE P n H| ≤ (offset:ℝ)+(slope:ℝ)*|H|) {b : Bounds}
    (check : checkRectangle scores moments (fun c r neg => b.checkFirstAt N moments.lo neg
      (cornerQuadratic neg c r β offset slope 0 linear (densityBand 0) omega skew))) :
    (atActual b N n).Contains (supportGapDefect P) H := by
  have pos := hN.trans_le hn
  obtain ⟨c,r,hc,hr,dom⟩ := first_quadratic_at pos first score cs rho rs beta hk hω hγ fourier
  exact (atActual b N n).first_at (first.conservation pos bad) rs rho.1 dom
    (check_first_actual hN hn rs (rectangle_at check hc hr _))

theorem next_bounds {N n : ℕ} (hN : 0 < N) (hn : N ≤ n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FixedIndex.FirstViolation n P H)
    (bad : esseenConstant < optimalConstant n) {scores moments linear omega skew : RationalRange}
    {β offset slope : ℚ} (score : scores.Contains (optimalConstant n)) (cs : 0 ≤ scores.lo)
    (rho : moments.Contains (thirdAbsoluteMoment P)) (rs : 0 ≤ moments.lo)
    (beta : |signedSecondMoment P| ≤ (β:ℝ))
    (hk : linear.Contains (k1Moment P)) (hω : omega.Contains (supportGapOmega P))
    (hγ : skew.Contains (thirdSignedMoment P))
    (fourier : |fourierRemainderE P n H| ≤ (offset:ℝ)+(slope:ℝ)*|H|) {previous b : Bounds}
    (old : (atActual previous N n).Contains (supportGapDefect P) H)
    (check : checkRectangle scores moments (fun c r neg => b.checkNextAt N previous neg
      (cornerQuadratic neg c r β offset slope (previous.correctionAt N r) linear (densityBand (previous.factorAt N)) omega skew))) :
    (atActual b N n).Contains (supportGapDefect P) H := by
  have pos := hN.trans_le hn
  have physical := unscaled hN hn f.law.supportGapDefect_nonneg old
  have radius := previous.abs_le physical
  obtain ⟨C,R,hC,hR,dom⟩ := refined_corner_at pos f bad score rho radius physical.1
  obtain ⟨c,hc,rfl⟩ := ConservationBudget.endpoint (a:=scores) hC
  obtain ⟨r,hr,rfl⟩ := ConservationBudget.endpoint (a:=moments) hR
  have nonneg {q : RationalRange} {x : ℝ} {t : ℚ} (h : q.Contains x)
      (lo : 0 ≤ q.lo) (side : t=q.lo ∨ t=q.hi) : 0 ≤ t := by
    rcases side with rfl|rfl
    · exact lo
    · exact lo.trans (by exact_mod_cast h.1.trans h.2)
  have scales := density_floor_mono hN hn ((max previous.minus previous.plus:ℚ):ℝ)
  have density := density_band_at pos ((previous.factorAt_cast N).le.trans
    (scales.trans (density_floor_at (Nat.cast_pos.mpr pos) radius).2))
  have estimate := corner_quadratic_at n (H:=H) (correction:=previous.correctionAt N r) f.law f.compact
    (nonneg score cs hc) (nonneg rho rs hr) beta hk hω hγ density fourier
  apply (atActual b N n).next_at pos old f.law.supportGapDefect_nonneg _ (check_next_actual hN hn (rectangle_at check hc hr _))
  apply dom.trans (_root_.le_trans _ estimate)
  rw [previous.correctionAt_cast N,previous.factorAt_cast N]
  have changePrice := mul_le_mul_of_nonneg_left (feedback_mono scales (r:ℝ) (previous.defect:ℝ)) (sq_nonneg H)
  linarith only [changePrice]

end Sharp.UniformTail
#print axioms Sharp.UniformTail.next_bounds
