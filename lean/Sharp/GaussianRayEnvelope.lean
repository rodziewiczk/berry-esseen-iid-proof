module

public import Sharp.GaussianContactDensity

/-! Fourth-order Gaussian contact for any positive preceding sample size.
The numerical inputs are a lower bound for its square root and an upper
bound for the scale of the next normalized sum. -/

@[expose] public section
noncomputable section
open BerryEsseen ProbabilityTheory
namespace Sharp.SupportRay.Envelope

def valid (e : Envelope) : Bool :=
  decide (0 < e.previous ∧ 0 < e.root ∧ e.root^2 ≤ e.previous ∧
    0 ≤ e.scale ∧ (e.previous+1:ℚ) ≤ e.scale^2*e.previous ∧ 0 ≤ e.excess)

theorem parameters {e : Envelope} (ok : e.valid) :
    0 < (e.previous:ℝ) ∧ 0 < (e.root:ℝ) ∧ (e.root:ℝ) ≤ Real.sqrt e.previous ∧
    supportScale ((e.previous:ℝ)+1) ≤ (e.scale:ℝ) := by
  obtain ⟨m,r,root,s,scale,_⟩ := of_decide_eq_true ok
  have hm : 0 < (e.previous:ℝ) := Nat.cast_pos.mpr m
  have hr : 0 < (e.root:ℝ) := by exact_mod_cast r
  have rb : (e.root:ℝ)^2 ≤ e.previous := by exact_mod_cast root
  have sb : (e.previous:ℝ)+1 ≤ (e.scale:ℝ)^2*e.previous := by exact_mod_cast scale
  refine ⟨hm,hr,(sq_le_sq₀ hr.le (Real.sqrt_nonneg _)).mp ?_,?_⟩
  · rwa [Real.sq_sqrt hm.le]
  · unfold supportScale
    rw [add_sub_cancel_right]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) ((Rat.cast_nonneg (K:=ℝ)).mpr s)).mp
    rw [Real.sq_sqrt (by positivity)]
    exact (div_le_iff₀ hm).mpr sb

theorem excess_bound {e : Envelope} (ok : e.valid) :
    supportScaleExcess ((e.previous:ℝ)+1) ≤ (e.excess:ℝ) := by
  have h := (parameters ok).2.2.2
  unfold supportScaleExcess excess
  push_cast
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_right h 1) (by positivity)) _

private theorem fourth_term {e : Envelope} (ok : e.valid) (z w : ℝ) :
    w/(24*Real.sqrt e.previous)*gaussianDensityD3 z ≤ (e.nextCoeff true:ℝ)*|w| := by
  obtain ⟨hm,hr,root,_⟩ := parameters ok
  have ratio := div_le_div_of_nonneg_left (abs_nonneg w)
    (show (0:ℝ) < 24*e.root by positivity)
    (mul_le_mul_of_nonneg_left root (by norm_num : (0:ℝ) ≤ 24))
  calc
    _ ≤ |w/(24*Real.sqrt e.previous)*gaussianDensityD3 z| := le_abs_self _
    _ = _ := by rw [abs_mul,abs_div,abs_of_pos (by positivity : 0 < 24*Real.sqrt e.previous)]
    _ ≤ _ := mul_le_mul ratio (third_derivative z) (abs_nonneg _) (by positivity)
    _ = _ := by simp only [nextCoeff,ite_true,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat]; ring

private theorem normalized_bound {e : Envelope} (ok : e.valid) (positive : Bool)
    {x : ℝ} (hx : 1 ≤ x) (H : ℝ) :
    GaussianContact.normalized e.previous H ((direction positive:ℝ)*x) ≤ e.inner positive x := by
  obtain ⟨hm,hr,root,_⟩ := parameters ok
  let t := (direction positive:ℝ)*x
  have abs_t : |t| = x := by cases positive <;> simp [t,direction,abs_of_nonneg (by linarith : 0 ≤ x)]
  have sq_t : t^2=x^2 := by rw [← sq_abs t,abs_t]
  have cubic : t^3-3*t = (direction positive:ℝ)*(x^3-3*x) := by
    cases positive <;> simp [t,direction]
    ring
  have fourth : t^4-6*t^2+3=x^4-6*x^2+3 := by
    cases positive <;> simp [t,direction]
    ring
  have rem := (abs_le.mp (GaussianContact.remainder hm H t (by nlinarith only [sq_t,hx,sq_nonneg (x-1)]))).2
  rw [abs_t] at rem
  let z := H/Real.sqrt e.previous
  have lead := leading_bound ((direction positive:ℝ)*(x^3-3*x)/6) z
  have next := fourth_term ok z (x^4-6*x^2+3)
  have er := div_le_div_of_nonneg_left (by nlinarith only [hx,sq_nonneg (x-1)] :
      0 ≤ (51/20:ℝ)*(3*x^2-2)) (show 0 < 48*(e.previous:ℝ)*e.root by positivity)
      (mul_le_mul_of_nonneg_left root (by positivity : 0 ≤ 48*(e.previous:ℝ)))
  have last : (51/20:ℝ)*(3*x^2-2)/(48*e.previous*Real.sqrt e.previous)
      ≤ (e.varianceError:ℝ)*(3*x^2-2) := by
    unfold varianceError
    push_cast
    convert er using 1
    ring
  change GaussianContact.normalized e.previous H t ≤ _
  unfold GaussianContact.mainTerm GaussianContact.errorBound at rem
  rw [cubic,fourth] at rem
  unfold inner fifthError
  push_cast
  have fifth : (6/5:ℝ)*(x^5+15*x)/(120*e.previous) =
      (6/5)/(120*e.previous)*(x^5+15*x) := by ring
  rw [fifth] at rem
  dsimp only [z] at lead next
  linarith only [rem,lead,next,last]

theorem inner_nonnegative {e : Envelope} (ok : e.valid) (positive : Bool) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ e.inner positive x := by
  obtain ⟨hm,hr,_,_⟩ := parameters ok
  have lead (a : ℝ) : 0 ≤ max ((density:ℝ)*a) (-(density:ℝ)*a/2) := by
    rcases le_total 0 a with ha | ha
    · exact (mul_nonneg (by norm_num [density]) ha).trans (le_max_left _ _)
    · exact (div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num [density]) ha) (by norm_num)).trans
        (le_max_right _ _)
  unfold inner nextCoeff fifthError varianceError
  simp only [ite_true]
  push_cast
  have x0 : 0 ≤ x := by linarith
  have nonneg : 0 ≤ 3*x^2-2 := by nlinarith only [hx,sq_nonneg (x-1)]
  exact add_nonneg (add_nonneg (add_nonneg (lead _) (mul_nonneg (by positivity) (abs_nonneg _)))
    (mul_nonneg (by positivity) (by positivity))) (mul_nonneg (by positivity) nonneg)

theorem gaussian_bound {e : Envelope} (ok : e.valid) (positive : Bool) {x : ℝ} (hx : 1 ≤ x) (H : ℝ) :
    predecessorGaussianTerm (e.previous+1) H ((direction positive:ℝ)*x) ≤ e.gaussianCap positive x := by
  obtain ⟨hm,_,_,scale⟩ := parameters ok
  let m := (e.previous:ℝ)
  let t := (direction positive:ℝ)*x
  have hm' : 0 < m := hm
  have factor : (m+1)*Real.sqrt (m+1) = (supportScale (m+1))^3*(m*Real.sqrt m) := by
    unfold supportScale
    rw [add_sub_cancel_right,pow_succ,Real.sq_sqrt (by positivity),Real.sqrt_div (by positivity)]
    field_simp [hm'.ne', (Real.sqrt_pos.mpr hm').ne']
  have n2 : 2 ≤ e.previous+1 := by have := Nat.cast_pos.mp hm; omega
  rw [predecessorGaussianTerm_eq_scaled _ n2, Nat.cast_add_one]
  change gaussianScaledContactTerm (m+1) H t ≤ _
  have eq : gaussianScaledContactTerm (m+1) H t = (supportScale (m+1))^3 * GaussianContact.normalized m H t := by
    unfold gaussianScaledContactTerm GaussianContact.normalized
    rw [add_sub_cancel_right, factor, mul_assoc]
  rw [eq]
  have nonneg : 0 ≤ supportScale (m+1) := Real.sqrt_nonneg _
  exact (mul_le_mul_of_nonneg_left (normalized_bound ok positive hx H) (pow_nonneg nonneg 3)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nonneg scale 3) (inner_nonnegative ok positive hx))

end Sharp.SupportRay.Envelope
