module

public import BerryEsseen.Analysis.RadialPricingAndKBounds

/-!
# Support-dependent pricing of the K1 cancellation kernel

The radial measure has mass rho-1. Its K1 cancellation kernel can be priced
at the actual support radius, instead of fixing that radius at six. The
proof is a scalar factorization; it requires no new certificate.

The explicit lower radius 41/20 makes the endpoint dominate the possible
negative part of the kernel and makes the resulting price increasing in
rho on [1,37/20]. No claim for arbitrary small support radii is made here.
-/

@[expose] public section
noncomputable section
open Set

namespace BerryEsseen

/-- The support-dependent radius of the K1 cancellation interval. -/
def supportK1Radius (R r : ℝ) : ℝ :=
  R * (R + 2 - (3 / 2 : ℝ) * r) / (R + 1 / 2) * (r - 1)

/-- The unsigned radial kernel is bounded above by its support endpoint.
The factored difference has positive denominators, including at u=0. -/
theorem radialK1Kernel_le_supportEndpoint {u R r : ℝ}
    (hR : (41 / 20 : ℝ) ≤ R) (hu : 0 ≤ u) (huR : u ≤ R)
    (hr : r ≤ 37 / 20) :
    u * (u + 2 - (3 / 2 : ℝ) * r) / (u + 1 / 2) ≤
      R * (R + 2 - (3 / 2 : ℝ) * r) / (R + 1 / 2) := by
  have huD : 0 < u + 1 / 2 := by positivity
  have hRD : 0 < R + 1 / 2 := by linarith
  have hRu : 0 ≤ R * u := mul_nonneg (by linarith) hu
  have hfactor : 0 ≤ (R - u) * (R * u + (R + u + 2 - (3 / 2 : ℝ) * r) / 2) :=
    mul_nonneg (sub_nonneg.mpr huR) (by linarith only [hR, hu, hr, hRu])
  apply (div_le_div_iff₀ huD hRD).2
  nlinarith only [hfactor]

/-- Uniform lower bound for the radial kernel before taking its absolute value. -/
theorem neg_bound_le_radialK1Kernel {u r : ℝ} (hu : 0 ≤ u)
    (hr : r ≤ 37 / 20) :
    -(31 / 40 : ℝ) ≤ u * (u + 2 - (3 / 2 : ℝ) * r) / (u + 1 / 2) := by
  apply (le_div_iff₀ (show 0 < u + 1 / 2 by positivity)).2
  have hprod : 0 ≤ ((111 / 40 : ℝ) - (3 / 2 : ℝ) * r) * u :=
    mul_nonneg (by linarith only [hr]) hu
  nlinarith only [hprod, sq_nonneg u]

/-- The chosen support endpoint dominates the entire possible negative part.
The lower radius is an explicit sufficient condition, not an acquired support bound. -/
theorem radialK1SupportEndpoint_ge {R r : ℝ}
    (hR : (41 / 20 : ℝ) ≤ R) (hr : r ≤ 37 / 20) :
    (31 / 40 : ℝ) ≤ R * (R + 2 - (3 / 2 : ℝ) * r) / (R + 1 / 2) := by
  apply (le_div_iff₀ (show 0 < R + 1 / 2 by linarith)).2
  have hquad : 0 ≤ (R - 41 / 20) * (R + 1 / 2) :=
    mul_nonneg (sub_nonneg.mpr hR) (by linarith)
  have hprod := mul_le_mul_of_nonneg_left hr (show 0 ≤ R by linarith)
  nlinarith only [hquad, hprod]

/-- Conventional replacement for the fixed-radius kernel certificate.
Both signs of x and the endpoints x=0, |x|=R are retained. -/
theorem abs_kCancelKernel_le_support {x R r : ℝ}
    (hR : (41 / 20 : ℝ) ≤ R) (hx : |x| ≤ R)
    (hr : r ∈ Icc (1 : ℝ) (37 / 20)) :
    |x * (|x| + 2 - (3 / 2 : ℝ) * r) / (|x| + 1 / 2)| ≤
      R * (R + 2 - (3 / 2 : ℝ) * r) / (R + 1 / 2) := by
  have habs : |x * (|x| + 2 - (3 / 2 : ℝ) * r) / (|x| + 1 / 2)| =
      |(|x|) * (|x| + 2 - (3 / 2 : ℝ) * r) / (|x| + 1 / 2)| := by
    rw [abs_div, abs_div, abs_mul, abs_mul, abs_abs]
  rw [habs, abs_le]
  exact ⟨(neg_le_neg (radialK1SupportEndpoint_ge hR hr.2)).trans
      (neg_bound_le_radialK1Kernel (abs_nonneg x) hr.2),
    radialK1Kernel_le_supportEndpoint hR (abs_nonneg x) hx hr.2⟩

/-- Nonnegativity of the cancellation radius on its actual moment range. -/
theorem supportK1Radius_nonneg {R r : ℝ}
    (hR : (41 / 20 : ℝ) ≤ R) (hr : r ∈ Icc (1 : ℝ) (37 / 20)) :
    0 ≤ supportK1Radius R r := by
  unfold supportK1Radius
  exact mul_nonneg
    ((show (0 : ℝ) ≤ 31 / 40 by norm_num).trans (radialK1SupportEndpoint_ge hR hr.2))
    (sub_nonneg.mpr hr.1)

/-- Exact difference used to freeze the cancellation radius at a rho-cell endpoint. -/
theorem supportK1Radius_sub (R a b : ℝ) :
    supportK1Radius R b - supportK1Radius R a =
      R / (R + 1 / 2) * (b - a) * (R + 7 / 2 - (3 / 2 : ℝ) * (a + b)) := by
  unfold supportK1Radius
  ring

/-- The support-dependent cancellation radius is increasing on the required
rho range. The lower support guard is essential for this particular argument. -/
theorem supportK1Radius_mono_rho {R a b : ℝ}
    (hR : (41 / 20 : ℝ) ≤ R) (hab : a ≤ b) (hb : b ≤ 37 / 20) :
    supportK1Radius R a ≤ supportK1Radius R b := by
  rw [← sub_nonneg, supportK1Radius_sub]
  exact mul_nonneg (mul_nonneg
    (div_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr hab))
    (by linarith)

/-- At radius six the scalar formula agrees exactly with the existing price. -/
theorem supportK1Radius_six (r : ℝ) :
    supportK1Radius 6 r = (96 - 18 * r) * (r - 1) / 13 := by
  unfold supportK1Radius
  norm_num
  ring

/-- Under a smaller valid support radius, the new cancellation interval is
contained in that obtained from any larger valid support radius. -/
theorem supportK1Radius_mono_support {A B r : ℝ}
    (hA : (41 / 20 : ℝ) ≤ A) (hAB : A ≤ B)
    (hr : r ∈ Icc (1 : ℝ) (37 / 20)) :
    supportK1Radius A r ≤ supportK1Radius B r := by
  exact mul_le_mul_of_nonneg_right
    (radialK1Kernel_le_supportEndpoint (hA.trans hAB) (by linarith) hAB hr.2)
    (sub_nonneg.mpr hr.1)

/-- Under a smaller valid support radius, the new cancellation interval is
contained in the old radius-six interval. -/
theorem supportK1Radius_le_six {R r : ℝ}
    (hR : (41 / 20 : ℝ) ≤ R) (hR6 : R ≤ 6)
    (hr : r ∈ Icc (1 : ℝ) (37 / 20)) :
    supportK1Radius R r ≤ (96 - 18 * r) * (r - 1) / 13 := by
  exact (supportK1Radius_mono_support hR hR6 hr).trans_eq (supportK1Radius_six r)

/-- Exact price at the proposed initial support and upper moment endpoint.
Neither endpoint is asserted to hold for an optimizer by this scalar equality. -/
theorem supportK1Radius_384_endpoint :
    supportK1Radius (96 / 25) (37 / 20) = (62526 / 27125 : ℝ) := by
  norm_num [supportK1Radius]

end BerryEsseen
