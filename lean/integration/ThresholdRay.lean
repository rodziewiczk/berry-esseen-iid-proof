module

public import integration.ThresholdHermite

/-! Polynomial exclusion of an entire support ray using the actual
threshold bound. Each uncertain coefficient is affine on its interval,
including the dilation on possibly negative Gaussian values. -/

@[expose] public section
open BerryEsseen ProbabilityTheory
namespace Sharp.SupportRay.Envelope

private theorem endpoint {a b : ℚ} {v : ℝ} (t : ℝ) (left : (a:ℝ) ≤ v) (right : v ≤ (b:ℝ)) :
    ∃ k ∈ [a,b], v*t ≤ (k:ℝ)*t := by
  rcases le_total 0 t with pos | neg
  · exact ⟨b,by simp,mul_le_mul_of_nonneg_right right pos⟩
  · exact ⟨a,by simp,mul_le_mul_of_nonpos_right left neg⟩

def quarticCap (e : Envelope) (Z : ℚ) := thirdCap Z/(24*e.root)

private theorem fourth_coeff {e : Envelope} (valid : e.valid) {H : ℝ} {M : ℚ} (h : |H| ≤ (M:ℝ)) :
    |gaussianDensityD3 (H/Real.sqrt e.previous)/(24*Real.sqrt e.previous)| ≤ (e.quarticCap (M/e.root):ℝ) := by
  obtain ⟨hm,hr,root_lower,_⟩ := parameters valid
  have cap := (hermite_interval (threshold_normalized valid h)).2.2
  rw [abs_div,abs_of_pos (by positivity : 0 < 24*Real.sqrt e.previous)]
  unfold quarticCap; rw [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat]
  exact div_le_div₀ ((abs_nonneg _).trans cap) cap (by positivity)
    (mul_le_mul_of_nonneg_left root_lower (by norm_num))

def pricedPolynomial (e : Envelope) (sg : Bool) (a b S scorePrice rho beta : ℚ) : Quintic :=
  let k := direction sg*a
  ⟨S*(3*b-2*e.varianceError)+scorePrice*rho*e.excess,
   S*(-k/2+15*e.fifthError)+3*scorePrice*beta, S*(-6*b+3*e.varianceError)+3/2*scorePrice*rho,
   S*k/6-scorePrice,S*b,S*e.fifthError⟩

def thresholdCheck (e : Envelope) (cap : ℚ) (sg : Bool) (rho beta M lo hi : ℚ) : Bool :=
  let Z := M/e.root
  decide (1 ≤ lo) &&
    [hermiteFloor Z,density].all (fun a => [-(e.quarticCap Z),e.quarticCap Z].all (fun b =>
      [1,e.scale^3].all (fun S => [score,cap].all (fun c =>
        decide ((e.pricedPolynomial sg a b S c rho beta).upper lo hi < 0)))))

private theorem factor {e : Envelope} (valid : e.valid) (H t : ℝ) :
    predecessorGaussianTerm (e.previous+1) H t =
      (supportScale ((e.previous:ℝ)+1))^3 * GaussianContact.normalized e.previous H t := by
  have hm := (parameters valid).1
  have hn : 2 ≤ e.previous+1 := by have := Nat.cast_pos.mp hm; omega
  let m : ℝ := e.previous
  have hp : 0 < m := hm
  have eq : (m+1)*Real.sqrt (m+1) = (supportScale (m+1))^3*(m*Real.sqrt m) := by
    unfold supportScale
    rw [add_sub_cancel_right,pow_succ,Real.sq_sqrt (by positivity),Real.sqrt_div (by positivity)]
    field_simp [hp.ne', (Real.sqrt_pos.mpr hp).ne']
  rw [predecessorGaussianTerm_eq_scaled _ hn, Nat.cast_add_one]
  change gaussianScaledContactTerm (m+1) H t = (supportScale (m+1))^3 * GaussianContact.normalized m H t
  unfold gaussianScaledContactTerm GaussianContact.normalized
  rw [add_sub_cancel_right,eq,mul_assoc]

theorem thresholdCheck_sound {e : Envelope} (valid : e.valid) {cap : ℚ} {sg : Bool} {rho beta M lo hi : ℚ} (check : e.thresholdCheck cap sg rho beta M lo hi)
    {H x C : ℝ} (h : |H| ≤ (M:ℝ)) (low : (lo:ℝ) ≤ x) (high : x ≤ (hi:ℝ))
    (cL : (score:ℝ) ≤ C) (cH : C ≤ (cap:ℝ)) :
    predecessorGaussianTerm (e.previous+1) H ((direction sg:ℝ)*x) + C*e.momentCap rho beta x < 0 := by
  obtain ⟨hm,hr,root_lower,scale_upper⟩ := parameters valid
  obtain ⟨lo1,all⟩ := Bool.and_eq_true_iff.mp check
  have x1 := ((Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true lo1)).trans low
  norm_num only [Rat.cast_one] at x1
  let t := (direction sg:ℝ)*x
  let z := H/Real.sqrt e.previous
  let Z := M/e.root
  have abs_t : |t| = x := by cases sg <;> simp [t,direction,abs_of_nonneg (by linarith : 0 ≤ x)]
  have sq_t : t^2=x^2 := by rw [← sq_abs t,abs_t]
  have cubic : t^3-3*t = (direction sg:ℝ)*(x^3-3*x) := by
    cases sg <;> simp [t,direction]; ring
  have fourth : t^4-6*t^2+3=x^4-6*x^2+3 := by cases sg <;> simp [t,direction]; ring
  obtain ⟨ll,uu,_⟩ := hermite_interval (threshold_normalized valid h)
  obtain ⟨a,ha,leading⟩ := endpoint ((t^3-3*t)/6) ll uu
  obtain ⟨bl,br⟩ := abs_le.mp (fourth_coeff valid h)
  obtain ⟨b,hb,quartic⟩ := endpoint (t^4-6*t^2+3)
    (show ((-e.quarticCap Z:ℚ):ℝ) ≤ _ by rw [Rat.cast_neg]; exact bl) br
  let G := (a:ℝ)*((direction sg:ℝ)*(x^3-3*x)/6)+(b:ℝ)*(x^4-6*x^2+3)+
    (e.fifthError:ℝ)*(x^5+15*x)+(e.varianceError:ℝ)*(3*x^2-2)
  have last : (51/20:ℝ)*(3*x^2-2)/(48*(e.previous:ℝ)*Real.sqrt e.previous) ≤ (e.varianceError:ℝ)*(3*x^2-2) := by
    have er := div_le_div_of_nonneg_left (by nlinarith only [x1,sq_nonneg (x-1)] :
        0 ≤ (51/20:ℝ)*(3*x^2-2)) (show (0:ℝ) < 48*(e.previous:ℝ)*e.root by positivity)
      (show (48:ℝ)*e.previous*e.root ≤ 48*(e.previous:ℝ)*Real.sqrt e.previous by gcongr)
    convert er using 1
    unfold varianceError; push_cast; ring
  have rem := (abs_le.mp (GaussianContact.remainder hm H t
    (by nlinarith only [sq_t,x1,sq_nonneg (x-1)]))).2
  rw [abs_t] at rem
  unfold GaussianContact.mainTerm GaussianContact.errorBound at rem
  rw [cubic] at leading
  rw [fourth] at quartic
  rw [cubic,fourth] at rem
  have small : GaussianContact.normalized e.previous H t ≤ G := by
    dsimp only [G]; unfold fifthError; push_cast
    linear_combination rem + leading + quartic + last
  have Slo : (1:ℝ) ≤ supportScale ((e.previous:ℝ)+1) := by
    unfold supportScale
    rw [add_sub_cancel_right]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hm]
    linarith
  have Scube : (1:ℝ) ≤ (supportScale ((e.previous:ℝ)+1))^3 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) Slo 3
  obtain ⟨S,hS,price⟩ := endpoint (a:=1) (b:=e.scale^3) G (by simpa using Scube)
    (by rw [Rat.cast_pow]; exact pow_le_pow_left₀ (by positivity) scale_upper 3)
  obtain ⟨c,hc,charge⟩ := endpoint (b:=cap) (e.momentCap rho beta x) cL (by simpa using cH)
  have bound := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp all a ha) b hb) S hS) c hc)
  have neg := ((e.pricedPolynomial sg a b S c rho beta).eval_le_upper low high).trans_lt
    ((Rat.cast_lt (K:=ℝ)).mpr bound)
  have identity : (S:ℝ)*G+(c:ℝ)*e.momentCap rho beta x = (e.pricedPolynomial sg a b S c rho beta).eval x := by
    unfold pricedPolynomial Quintic.eval momentCap; dsimp only [G]; push_cast; ring
  change predecessorGaussianTerm (e.previous+1) H t + _ < 0
  rw [factor valid]
  exact (add_le_add ((mul_le_mul_of_nonneg_left small (by positivity)).trans price) charge).trans_lt
    (by rw [identity]; simpa only [Rat.cast_zero] using neg)

end Sharp.SupportRay.Envelope
