module

public import BerryEsseen.Analysis.PrawitzSmoothing

/-!
# Endpoint bounds for the compact Prawitz quadrature

Write `F(x) = √(1 + (1/x − cot x)²)`. On the open unit interval the two
kernel moduli are `(1-t) F(π(1-t))` and `(1-t) F(πt)`. The factor `F`
is increasing on `(0,π)`. A single evaluation at the left endpoint therefore
bounds the ordinary kernel on an entire panel. For the correction kernel we
bound the two positive factors at opposite endpoints.
-/

@[expose] public section

namespace BerryEsseen

private noncomputable def cotSurplus (x : ℝ) : ℝ := 1 / x - Real.cos x / Real.sin x

private theorem hasDerivAt_cotSurplus {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt cotSurplus (1 / Real.sin x ^ 2 - 1 / x ^ 2) x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have h := ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hx.1.ne').sub
    ((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hs.ne')
  convert h using 1
  · rfl
  have hsc : -Real.sin x * Real.sin x - Real.cos x * Real.cos x = -1 := by
    nlinarith [Real.sin_sq_add_cos_sq x]
  rw [hsc]
  simp only [id_eq]
  ring

private theorem monotoneOn_cotSurplus : MonotoneOn cotSurplus (Set.Ioo 0 Real.pi) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo ..)
    (f' := fun x => 1 / Real.sin x ^ 2 - 1 / x ^ 2)
  · exact fun x hx => (hasDerivAt_cotSurplus hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hasDerivAt_cotSurplus (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    obtain ⟨h0, hpi⟩ := interior_subset hx
    have hs := Real.sin_pos_of_pos_of_lt_pi h0 hpi
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hs)
      (pow_le_pow_left₀ hs.le (sin_le_self_of_nonneg h0.le) 2))

/-- The cotangent surplus increases with its argument throughout `(0,π)`. -/
theorem monotoneOn_prawitzCotSurplus :
    MonotoneOn (fun x => 1 / x - Real.cos x / Real.sin x) (Set.Ioo 0 Real.pi) :=
  monotoneOn_cotSurplus

private noncomputable def cotFactor (x : ℝ) : ℝ := Real.sqrt (1 + cotSurplus x ^ 2)

private theorem monotoneOn_cotFactor : MonotoneOn cotFactor (Set.Ioo 0 Real.pi) := by
  intro x hx y hy hxy
  exact Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀
    (cotSurplus_nonneg_of_mem_Ioo hx) (monotoneOn_cotSurplus hx hy hxy) 2) 1)

private theorem pi_mul_mem {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Real.pi * t ∈ Set.Ioo 0 Real.pi :=
  ⟨mul_pos Real.pi_pos h0, by simpa using mul_lt_mul_of_pos_left h1 Real.pi_pos⟩

/-- The ordinary modulus decreases up to its left limit at one. The literal
value at one is excluded from this statement. -/
theorem antitoneOn_norm_prawitzKernelK2 : AntitoneOn (fun t => ‖prawitzKernelK2 t‖)
    (Set.Ioo (0 : ℝ) 1) := by
  intro l hl t ht hlt
  change ‖prawitzKernelK2 t‖ ≤ ‖prawitzKernelK2 l‖
  rw [norm_prawitzKernelK2_eq_of_ne_one ht.2.ne, norm_prawitzKernelK2_eq_of_ne_one hl.2.ne,
    abs_of_pos (sub_pos.mpr ht.2), abs_of_pos (sub_pos.mpr hl.2)]
  apply mul_le_mul (sub_le_sub_left hlt 1) _ (Real.sqrt_nonneg _) (sub_nonneg.mpr hl.2.le)
  exact monotoneOn_cotFactor (pi_mul_mem (by linarith [ht.2]) (by linarith [ht.1]))
    (pi_mul_mem (by linarith [hl.2]) (by linarith [hl.1]))
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hlt 1) Real.pi_pos.le)

/-- Majorize the correction kernel on a panel by bounding the decreasing factor
at its left endpoint and the increasing cotangent surplus at its right. -/
theorem norm_prawitzKernelK2_correction_le_endpoints {l t r s : ℝ} (hlt : l ≤ t)
    (htr : t ≤ r) (h0 : 0 < t) (hr1 : r < 1)
    (hs : 1 / (Real.pi * r) - Real.cos (Real.pi * r) / Real.sin (Real.pi * r) ≤ s) :
    ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ ≤
      (1 - l) * Real.sqrt (1 + s ^ 2) := by
  have ht1 := htr.trans_lt hr1
  have hrt := pi_mul_mem (h0.trans_le htr) hr1
  rw [norm_prawitzKernelK2_sub_I_div_eq h0.ne', abs_of_pos (sub_pos.mpr ht1)]
  apply mul_le_mul (sub_le_sub_left hlt 1) _ (Real.sqrt_nonneg _)
    (sub_nonneg.mpr (hlt.trans ht1.le))
  exact (monotoneOn_cotFactor (pi_mul_mem h0 ht1) hrt
    (mul_le_mul_of_nonneg_left htr Real.pi_pos.le)).trans
    (Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀
      (cotSurplus_nonneg_of_mem_Ioo hrt) hs 2) 1))

end BerryEsseen
