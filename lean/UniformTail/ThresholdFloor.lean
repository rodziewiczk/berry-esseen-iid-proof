module

public import UniformTail.RayFloor
public import integration.ThresholdRay
import all integration.ThresholdRay

/-! A threshold-dependent support cut can be applied above its floor.
The Hermite coefficients use the same normalized threshold interval.
The two Taylor errors decrease with the preceding sample size. -/

@[expose] public section
open Real BerryEsseen ProbabilityTheory Sharp.SupportRay Sharp.SupportRay.Envelope
namespace Sharp.UniformTail

theorem threshold_at_floor {e : Envelope} (valid : e.valid) {m : ℕ} (hmn : e.previous ≤ m) {cap : ℚ} {sg : Bool} {rho beta M lo hi : ℚ} (check : e.thresholdCheck cap sg rho beta M lo hi)
    {H x C : ℝ} (h : |H| ≤ (M:ℝ)) (low : (lo:ℝ) ≤ x) (high : x ≤ (hi:ℝ))
    (cL : (score:ℝ) ≤ C) (cH : C ≤ (cap:ℝ)) :
    predecessorGaussianTerm (m+1) H ((direction sg:ℝ)*x) + C*e.momentCap rho beta x < 0 := by
  let actual := liftRay e m
  have admissible : actual.valid := ray_valid valid hmn
  obtain ⟨hm,hr,root_lower,scale_upper⟩ := parameters admissible
  change (0:ℝ) < m at hm
  change (0:ℝ) < e.root at hr
  change (e.root:ℝ) ≤ Real.sqrt m at root_lower
  change supportScale ((m:ℝ)+1) ≤ (e.scale:ℝ) at scale_upper
  have floor_pos := (parameters valid).1
  have ordered : (e.previous:ℝ) ≤ m := by exact_mod_cast hmn
  obtain ⟨lo1,all⟩ := Bool.and_eq_true_iff.mp check
  have x1 := ((Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true lo1)).trans low
  norm_num only [Rat.cast_one] at x1
  let t := (direction sg:ℝ)*x
  let z := H/Real.sqrt m
  let Z := M/e.root
  have abs_t : |t| = x := by cases sg <;> simp [t,direction,abs_of_nonneg (by linarith : 0 ≤ x)]
  have sq_t : t^2=x^2 := by rw [← sq_abs t,abs_t]
  have cubic : t^3-3*t = (direction sg:ℝ)*(x^3-3*x) := by
    cases sg <;> simp [t,direction]; ring
  have fourth : t^4-6*t^2+3=x^4-6*x^2+3 := by cases sg <;> simp [t,direction]; ring
  obtain ⟨ll,uu,_⟩ := hermite_interval (threshold_normalized admissible h)
  obtain ⟨a,ha,leading⟩ := endpoint ((t^3-3*t)/6) ll uu
  obtain ⟨bl,br⟩ := abs_le.mp (fourth_coeff admissible h)
  obtain ⟨b,hb,quartic⟩ := endpoint (t^4-6*t^2+3)
    (show ((-e.quarticCap Z:ℚ):ℝ) ≤ _ by rw [Rat.cast_neg]; exact bl) br
  let G := (a:ℝ)*((direction sg:ℝ)*(x^3-3*x)/6)+(b:ℝ)*(x^4-6*x^2+3)+
    (e.fifthError:ℝ)*(x^5+15*x)+(e.varianceError:ℝ)*(3*x^2-2)
  have last : (51/20:ℝ)*(3*x^2-2)/(48*(m:ℝ)*Real.sqrt m) ≤ (e.varianceError:ℝ)*(3*x^2-2) := by
    have er := div_le_div_of_nonneg_left (by nlinarith only [x1,sq_nonneg (x-1)] :
        0 ≤ (51/20:ℝ)*(3*x^2-2)) (show (0:ℝ) < 48*(e.previous:ℝ)*e.root by positivity)
      (show (48:ℝ)*e.previous*e.root ≤ 48*(m:ℝ)*Real.sqrt m by gcongr)
    convert er using 1
    unfold varianceError; push_cast; ring
  have rem := (abs_le.mp (GaussianContact.remainder hm H t
    (by nlinarith only [sq_t,x1,sq_nonneg (x-1)]))).2
  rw [abs_t] at rem
  unfold GaussianContact.mainTerm GaussianContact.errorBound at rem
  rw [cubic] at leading
  rw [fourth] at quartic
  rw [cubic,fourth] at rem
  have small : GaussianContact.normalized m H t ≤ G := by
    have x0 : 0 ≤ x := by linarith
    have fifth : (1 / (100*(m:ℝ))) * (x^5+15*x) ≤ (1/(100*(e.previous:ℝ)))*(x^5+15*x) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left ordered (by norm_num))) (by positivity)
    dsimp only [G]; unfold fifthError; push_cast
    dsimp only [actual,liftRay] at leading quartic rem
    linear_combination rem + leading + quartic + last + fifth
  have Slo : (1:ℝ) ≤ supportScale ((m:ℝ)+1) := by
    unfold supportScale
    rw [add_sub_cancel_right]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hm]
    linarith
  have Scube : (1:ℝ) ≤ (supportScale ((m:ℝ)+1))^3 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) Slo 3
  obtain ⟨S,hS,price⟩ := endpoint (a:=1) (b:=e.scale^3) G (by simpa using Scube)
    (by rw [Rat.cast_pow]; exact pow_le_pow_left₀ (by positivity) scale_upper 3)
  obtain ⟨c,hc,charge⟩ := endpoint (b:=cap) (e.momentCap rho beta x) cL (by simpa using cH)
  have bound := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp all a ha) b hb) S hS) c hc)
  have neg := ((e.pricedPolynomial sg a b S c rho beta).eval_le_upper low high).trans_lt
    ((Rat.cast_lt (K:=ℝ)).mpr bound)
  have identity : (S:ℝ)*G+(c:ℝ)*e.momentCap rho beta x = (e.pricedPolynomial sg a b S c rho beta).eval x := by
    unfold pricedPolynomial Quintic.eval momentCap; dsimp only [G]; push_cast; ring
  change predecessorGaussianTerm (m+1) H t + _ < 0
  have factorization : predecessorGaussianTerm (m+1) H t =
      (supportScale ((m:ℝ)+1))^3 * GaussianContact.normalized m H t := factor admissible H t
  rw [factorization]
  exact (add_le_add ((mul_le_mul_of_nonneg_left small (by positivity)).trans price) charge).trans_lt
    (by rw [identity]; simpa only [Rat.cast_zero] using neg)

end Sharp.UniformTail
#print axioms Sharp.UniformTail.threshold_at_floor
