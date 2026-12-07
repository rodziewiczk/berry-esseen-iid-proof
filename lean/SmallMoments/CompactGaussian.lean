module

public import BerryEsseen.Analysis.GaussianSupportEnvelope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A spatial Taylor bound for the support test in Appendix E.4.
Keep the variance correction together with the spatial remainder: their
common third-derivative kernel changes sign just once, at displacement one. -/

@[expose] public section
noncomputable section
open Set BerryEsseen
namespace Sharp.SmallMoments

private theorem compare_increment {f g f' g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (order : ∀ x ∈ Icc a b, f' x ≤ g' x) : f b - f a ≤ g b - g a := by
  have d x := (hg x).sub (hf x)
  have mono : MonotoneOn (g-f) (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x _ => (d x).continuousAt.continuousWithinAt)
    (fun x _ => (d x).differentiableAt.differentiableWithinAt)
    (fun x hx => (d x).deriv ▸ sub_nonneg.mpr (order x (interior_subset hx)))
  have h := mono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  change g a - f a ≤ g b - f b at h
  linarith

private theorem abs_increment {f g f' g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (order : ∀ x ∈ Icc a b, |f' x| ≤ g' x) : |f b - f a| ≤ g b - g a := by
  apply abs_le.mpr
  constructor
  · have h := compare_increment hab (fun x => (hf x).neg) hg
      (fun x hx => (neg_le_abs _).trans (order x hx))
    change -f b - -f a ≤ g b - g a at h
    linarith
  · exact compare_increment hab hf hg (fun x hx => (le_abs_self _).trans (order x hx))

/-- The integrated absolute Peano kernel on [0,z], for z ≥ 1. -/
private theorem kernel_bound {F D E J : ℝ → ℝ} {A s z M : ℝ}
    (hF : ∀ x, HasDerivAt F (D x) x) (hD : ∀ x, HasDerivAt D (E x) x)
    (hE : ∀ x, HasDerivAt E (J x) x) (bound : ∀ x, |J x| ≤ M)
    (hs : |s| = 1) (hz : 1 ≤ z) :
    |F A - E A / 2 -
      (F (A+s*z) - s*z*D (A+s*z) + (z^2-1)/2*E (A+s*z))| ≤
      M*(z^3/6-z/2+2/3) := by
  let x (v : ℝ) := A+s*v
  let K (v : ℝ) := F (x v) - s*v*D (x v) + (v^2-1)/2*E (x v)
  have sq : s^2=1 := by rw [← sq_abs,hs]; norm_num
  have dx (v : ℝ) : HasDerivAt x s v := by
    simpa [x] using ((hasDerivAt_id v).const_mul s).const_add A
  have dk (v : ℝ) : HasDerivAt K (s*(v^2-1)/2 * J (x v)) v := by
    have d := (((hF _).comp v (dx v)).sub (((hasDerivAt_id v).const_mul s).mul
      ((hD _).comp v (dx v)))).add (((((hasDerivAt_id v).pow 2).sub_const 1).div_const 2).mul
      ((hE _).comp v (dx v)))
    convert d using 1
    · rfl
    · dsimp; linear_combination v * E (x v) * sq
  let G (v : ℝ) := M*(v^3/6-v/2)
  have dg (v : ℝ) : HasDerivAt G (M*((v^2-1)/2)) v := by
    convert ((((hasDerivAt_id v).pow 3).div_const 6).sub
      ((hasDerivAt_id v).div_const 2)).const_mul M using 1
    · rfl
    · dsimp; ring
  have estimate (v : ℝ) : |s*(v^2-1)/2*J (x v)| ≤ M*(|v^2-1|/2) := by
    rw [abs_mul,abs_div,abs_mul,hs,one_mul,show |(2:ℝ)|=2 by norm_num,mul_comm M]
    exact mul_le_mul_of_nonneg_left (bound _) (by positivity)
  have left := abs_increment (a:=0) (b:=1) (by norm_num) dk (fun v => (dg v).neg)
    (fun v hv => by
      have h := estimate v
      rw [abs_of_nonpos (by nlinarith only [mul_nonneg hv.1 (sub_nonneg.mpr hv.2),hv.2] :
        v^2-1 ≤ 0)] at h
      linarith only [h])
  have right := abs_increment hz dk dg (fun v hv => by
    have h := estimate v
    rwa [abs_of_nonneg (by nlinarith only [hv.1,sq_nonneg (v-1)] : 0 ≤ v^2-1)] at h)
  have both := abs_sub_le (K 0) (K 1) (K z)
  rw [abs_sub_comm (K 1) (K 0)] at left
  rw [abs_sub_comm (K z) (K 1)] at right
  have total := both.trans (add_le_add left right)
  convert total using 1 <;> simp [K,x,G] <;> congr 1 <;> ring

/-- Uniform in the threshold and the index. This bound is sufficient at
radius four, so the support theorem needs no table of Gaussian values. -/
theorem gaussian_contact_on_ray {n : ℕ} (hn : 2 ≤ n) (H t : ℝ) (ht : 1 ≤ |t|) :
    predecessorGaussianTerm n H t ≤ (2/5:ℝ)*(|t|^3/6-|t|/2+2/3)+1/4 := by
  let w : ℝ := n
  have hw : 2 ≤ w := by dsimp [w]; exact_mod_cast hn
  have hw0 : 0 < w := by linarith
  have pos : 0 < w * Real.sqrt w := mul_pos hw0 (Real.sqrt_pos.mpr hw0)
  obtain ⟨s,hs,eq⟩ : ∃ s : ℝ, |s|=1 ∧ s*|t|=t := by
    rcases le_total 0 t with hp|hm
    · exact ⟨1,by norm_num,by simp [abs_of_nonneg hp]⟩
    · exact ⟨-1,by norm_num,by simp [abs_of_nonpos hm]⟩
  have spatial := kernel_bound (A:=H-t) (z:=|t|) (hF:=fun x => hasDerivAt_gaussianScaledCDF_x w x)
    (fun x => hasDerivAt_gaussianScaledD1_x hw0 x) (fun x => hasDerivAt_gaussianScaledD2_x hw0 x)
    (fun x => abs_gaussianScaledD3_le hw0 x) hs ht
  rw [eq,sub_add_cancel,sq_abs] at spatial
  have variance := gaussianScaled_variance_remainder (w:=w) (by linarith) (H-t)
  have joint := add_le_add ((le_abs_self _).trans spatial) ((le_abs_self _).trans variance)
  have charged := mul_le_mul_of_nonneg_left joint pos.le
  have scale := gaussian_variance_scale_lt_one_quarter hw
  rw [predecessorGaussianTerm_eq_scaled n hn]
  change gaussianScaledContactTerm w H t ≤ _
  unfold gaussianScaledContactTerm
  simp only [mul_add] at charged
  have cancel (a : ℝ) : w*Real.sqrt w*((2/5)/(w*Real.sqrt w)*a) = (2/5)*a := by
    field_simp [pos.ne']
  simp only [cancel, mul_one_div] at charged
  linarith only [charged,scale]

end Sharp.SmallMoments
