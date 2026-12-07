module

public import integration.FourierPairEvent

/-! Average a fixed-separation period estimate over the selected pairs.
Its dependence on the distance is affine in the squared distance, so the
conditional moment recorded for the event suffices. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.HighFrequency

def periodKernelAt (n : ℕ) (α D t : ℝ) : ℝ := Real.exp (-(n:ℝ)*α*Real.sin (t*D/2)^2)/t^3

theorem PairBounds.average (n : ℕ) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {E : Set (ℝ × ℝ)} {α S d : ℚ} (event : PairBounds P E α S d) {b A B : ℝ}
    (hb : 0 < b) (hB : 0 ≤ B)
    (fixed : ∀ D : ℝ, (d:ℝ) ≤ D →
      (∫ t in Ioi b, periodKernelAt n α D t) ≤ A+B*D^2) :
    (∫ t in Ioi b, ‖marginalCharFun P t‖^n/t^3) ≤ A+B*(S:ℝ) := by
  let μ := (pairLaw P).restrict E
  let ν := volume.restrict (Ioi b)
  let mass := (pairLaw P).real E
  let K (z : ℝ × (ℝ × ℝ)) := periodKernelAt n α |z.2.1-z.2.2| z.1
  have ha : (0:ℝ) < α := by exact_mod_cast event.positive
  have hm : 0 < mass := ha.trans_le event.mass
  have kernel : Integrable K (ν.prod μ) := by
    have dom := (integrableOn_inv_cube_Ioi hb).mul_prod (integrable_const (μ:=μ) (1:ℝ))
    have meas : Measurable K := by dsimp [K,periodKernelAt]; fun_prop
    apply dom.mono' meas.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_Ioi (a:=b)))] with z hz
    have pos := hb.trans hz
    dsimp only [K,periodKernelAt]; rw [Real.norm_eq_abs,abs_of_pos (div_pos (Real.exp_pos _) (pow_pos pos 3)),mul_one]
    apply div_le_div_of_nonneg_right _ (pow_pos pos 3).le
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) ha.le) (sq_nonneg _))
  have jensen : (∫ t in Ioi b, ‖marginalCharFun P t‖^n/t^3) ≤
      ∫ t, (∫ p, K (t,p) ∂μ)/mass ∂ν := by
    apply setIntegral_mono_on (integrableOn_norm_marginalCharFun_pow_div_cube P n hb)
      (kernel.integral_prod_left.div_const _) measurableSet_Ioi
    intro t ht
    have point := norm_marginalCharFun_pow_le_pairCondExpect_exp_sin_sq P event.measurable ha event.mass n t
    apply (div_le_div_of_nonneg_right point (pow_pos (hb.trans ht) 3).le).trans_eq
    dsimp only [K,periodKernelAt,μ,mass,pairCondExpect]; rw [integral_div]; ring
  rw [integral_div,←integral_prod K kernel,integral_prod_symm K kernel] at jensen
  have hi := law.integrable_pair_sub_sq.restrict (s:=E)
  have compare : (∫ p, ∫ t, K (t,p) ∂ν ∂μ) ≤ ∫ p, A+B*(p.1-p.2)^2 ∂μ := by
    apply integral_mono_ae kernel.integral_prod_right ((integrable_const A).fun_add (hi.const_mul B))
    filter_upwards [event.separation] with p hp
    simpa [K,ν,sq_abs] using fixed |p.1-p.2| hp
  have estimate := jensen.trans (div_le_div_of_nonneg_right compare hm.le)
  rw [integral_add (integrable_const A) (hi.const_mul B),integral_const_mul] at estimate
  change _ ≤ ((∫ _ in E, A ∂pairLaw P)+B*(∫ p in E, (p.1-p.2)^2 ∂pairLaw P))/mass at estimate
  rw [setIntegral_const,smul_eq_mul] at estimate
  have convert_average : (mass*A+B*(∫ p in E, (p.1-p.2)^2 ∂pairLaw P))/mass =
      A+B*pairCondSqDist P E := by unfold pairCondSqDist pairCondExpect; dsimp [mass] at *; field_simp [hm.ne']
  rw [convert_average] at estimate
  exact estimate.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left event.second hB))

end Sharp.HighFrequency
