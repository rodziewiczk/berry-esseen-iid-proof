module

public import BerryEsseen.Analysis.UniformPrawitzMajorant
public import BerryEsseen.Probability.UniformPrawitzReduction

/-!
# A one-parameter Prawitz envelope

For `a = rho / sqrt n`, `n ≥ 40` and `rho ≥ 37/20`, the cutoff `4/rho`
reduces every characteristic-function estimate to an explicit function of
`a,t`. The effective moment floor `max (37/20) (6a)` retains the relation
between sample size and moments. The geometric correction keeps the decay
lost by replacing the mixed power sum by its largest summand.

All integrals use the literal project kernel. Its endpoint value at one is
irrelevant to Lebesgue integration; no pointwise continuous extension is
silently substituted.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

def uniformPrawitzRho (a : ℝ) : ℝ := max (37 / 20) (6 * a)
def uniformPrawitzReciprocal (a : ℝ) : ℝ := min (1 / 40) ((20 * a / 37) ^ 2)
def uniformPrawitzTau (a : ℝ) : ℝ := 2 / 25 + a / 2
def uniformPrawitzY (a t : ℝ) : ℝ := (4 * t / a) ^ 2
def uniformPrawitzQ (a t : ℝ) : ℝ :=
  fourierProfileQ ((1 + 1 / uniformPrawitzRho a) * (4 * t))
def uniformPrawitzModulus (a t : ℝ) : ℝ :=
  Real.exp (-uniformPrawitzY a t * uniformPrawitzQ a t)
def uniformPrawitzGaussian (a t : ℝ) : ℝ := Real.exp (-uniformPrawitzY a t / 2)
def uniformPrawitzError (a t : ℝ) : ℝ :=
  (4 * t) * uniformPrawitzY a t / 6 +
    uniformPrawitzReciprocal a * uniformPrawitzY a t ^ 2 / 8
def uniformPrawitzDifference (a t : ℝ) : ℝ :=
  min
    (uniformPrawitzError a t *
      Real.exp (-(1 - uniformPrawitzReciprocal a) * uniformPrawitzY a t *
        uniformPrawitzQ a t) *
      min 1 (exponentialAverageDecay
        (uniformPrawitzY a t * (1 / 2 - uniformPrawitzQ a t)) + uniformPrawitzReciprocal a))
    (uniformPrawitzModulus a t + uniformPrawitzGaussian a t)

def uniformPrawitzTail (a : ℝ) : ℝ :=
  let z := uniformPrawitzY a (uniformPrawitzTau a) / 2
  Real.exp (-z) * (1 / z - 1 / (z + 1) ^ 2) / (2 * Real.pi)

/-- The scalar quantity to be bounded by a separate rigorous quadrature
certificate. This definition does not assert a numerical bound. -/
def uniformPrawitzCap (a : ℝ) : ℝ :=
  ((∫ t in Ioc 0 (uniformPrawitzTau a),
      ‖prawitzKernelK2 t‖ * uniformPrawitzDifference a t) +
    (∫ t in Ioc (uniformPrawitzTau a) 1,
      ‖prawitzKernelK2 t‖ * uniformPrawitzModulus a t) +
    (∫ t in Ioc 0 (uniformPrawitzTau a),
      ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
        uniformPrawitzGaussian a t) + uniformPrawitzTail a) / a

theorem uniformPrawitzRho_pos (a : ℝ) : 0 < uniformPrawitzRho a :=
  (by norm_num : (0 : ℝ) < 37 / 20).trans_le (le_max_left _ _)

theorem uniformPrawitzReciprocal_nonneg (a : ℝ) : 0 ≤ uniformPrawitzReciprocal a :=
  le_min (by norm_num) (sq_nonneg _)

theorem uniformPrawitzReciprocal_le_one (a : ℝ) : uniformPrawitzReciprocal a ≤ 1 :=
  (min_le_left _ _).trans (by norm_num)

theorem uniformPrawitzTau_mem {a : ℝ} (ha : 0 < a) (ha4 : a ≤ 4 / 3) :
    uniformPrawitzTau a ∈ Ioc (0 : ℝ) 1 := by
  unfold uniformPrawitzTau
  constructor <;> linarith

theorem uniformPrawitzQ_mem (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    uniformPrawitzQ a t ∈ Icc (0 : ℝ) (1 / 2) := by
  unfold uniformPrawitzQ
  exact ⟨fourierProfileQ_nonneg _, fourierProfileQ_le_half (by
    have := uniformPrawitzRho_pos a
    positivity)⟩

private theorem StandardizedLaw.uniformPrawitz_profile_lower
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {n : ℕ} (hn : 40 ≤ n)
    (hr : (37 / 20 : ℝ) ≤ thirdAbsoluteMoment P) {t : ℝ} (ht : 0 ≤ t) :
    uniformPrawitzQ (normalizedThirdMoment P n) t ≤
      fourierProfileQ ((thirdAbsoluteMoment P + 1) * |4 / thirdAbsoluteMoment P * t|) := by
  have hρ := hP.thirdAbsoluteMoment_pos
  have he := normalizedThirdMoment_effective_rho_lower hP hn hr
  have he0 := uniformPrawitzRho_pos (normalizedThirdMoment P n)
  change uniformPrawitzRho (normalizedThirdMoment P n) ≤ thirdAbsoluteMoment P at he
  have hinv := one_div_le_one_div_of_le he0 he
  have harg : (thirdAbsoluteMoment P + 1) * |4 / thirdAbsoluteMoment P * t| ≤
      (1 + 1 / uniformPrawitzRho (normalizedThirdMoment P n)) * (4 * t) := by
    rw [abs_of_nonneg (by positivity)]
    calc
      (thirdAbsoluteMoment P + 1) * (4 / thirdAbsoluteMoment P * t) =
          (1 + 1 / thirdAbsoluteMoment P) * (4 * t) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  apply antitoneOn_fourierProfileQ _ _ harg
  · exact mul_nonneg (by positivity) (abs_nonneg _)
  · change 0 ≤ _
    positivity

/-- Normalized actual characteristic-function modulus, without support or
higher-moment assumptions. -/
theorem StandardizedLaw.norm_marginalCharFun_pow_le_uniformPrawitzModulus
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {n : ℕ} (hn : 40 ≤ n)
    (hr : (37 / 20 : ℝ) ≤ thirdAbsoluteMoment P) {t : ℝ} (ht : 0 ≤ t) :
    ‖marginalCharFun P (4 / thirdAbsoluteMoment P * t) ^ n‖ ≤
      uniformPrawitzModulus (normalizedThirdMoment P n) t := by
  have hη := hP.surrogateEta_le_absFirstMoment.trans hP.absFirstMoment_le_one
  have h := hP.norm_marginalCharFun_pow_le_exp_of_profile_lower
    (show thirdAbsoluteMoment P + surrogateEta P ≤ thirdAbsoluteMoment P + 1 by linarith)
    (hP.uniformPrawitz_profile_lower hn hr ht) n
  have hid := hP.normalizedThirdMoment_cutoff_identity (by omega : 0 < n) 4 t
  unfold uniformPrawitzModulus uniformPrawitzY
  convert h using 1
  congr 1
  rw [← hid]
  ring

private theorem StandardizedLaw.uniformPrawitz_error_bound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {n : ℕ} (hn : 40 ≤ n)
    (hr : (37 / 20 : ℝ) ≤ thirdAbsoluteMoment P) {t : ℝ} (ht : 0 ≤ t) :
    (n : ℝ) * (thirdAbsoluteMoment P * |4 / thirdAbsoluteMoment P * t| ^ 3 / 6 +
      (4 / thirdAbsoluteMoment P * t) ^ 4 / 8) ≤
      uniformPrawitzError (normalizedThirdMoment P n) t := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hρ := hP.thirdAbsoluteMoment_pos
  have ha := hP.normalizedThirdMoment_pos hn0
  have hid := normalizedThirdMoment_sq_identity P hn0
  have hrec := normalizedThirdMoment_reciprocal_index_bound hP hn hr
  change 1 / (n : ℝ) ≤ uniformPrawitzReciprocal (normalizedThirdMoment P n) at hrec
  rw [abs_of_nonneg (by positivity)]
  have hY : (n : ℝ) * (4 / thirdAbsoluteMoment P * t) ^ 2 =
      uniformPrawitzY (normalizedThirdMoment P n) t := by
    simpa only [uniformPrawitzY, mul_pow, mul_assoc] using
      hP.normalizedThirdMoment_cutoff_identity hn0 4 t
  have heq : (n : ℝ) * (thirdAbsoluteMoment P * (4 / thirdAbsoluteMoment P * t) ^ 3 / 6 +
      (4 / thirdAbsoluteMoment P * t) ^ 4 / 8) =
      (4 * t) * uniformPrawitzY (normalizedThirdMoment P n) t / 6 +
        (1 / (n : ℝ)) * uniformPrawitzY (normalizedThirdMoment P n) t ^ 2 / 8 := by
    rw [← hY]
    field_simp
  rw [heq]
  unfold uniformPrawitzError
  gcongr

/-- Normalized geometric comparison of the actual iid characteristic function
with its Gaussian comparator. -/
theorem StandardizedLaw.norm_marginalCharFun_pow_sub_exp_le_uniformPrawitzDifference
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {n : ℕ} (hn : 40 ≤ n)
    (hr : (37 / 20 : ℝ) ≤ thirdAbsoluteMoment P) {t : ℝ} (ht : 0 ≤ t) :
    ‖marginalCharFun P (4 / thirdAbsoluteMoment P * t) ^ n -
      (Real.exp (-(n : ℝ) * (4 / thirdAbsoluteMoment P) ^ 2 * t ^ 2 / 2) : ℂ)‖ ≤
      uniformPrawitzDifference (normalizedThirdMoment P n) t := by
  let a := normalizedThirdMoment P n
  let q := uniformPrawitzQ a t
  let d := uniformPrawitzReciprocal a
  have hη := hP.surrogateEta_le_absFirstMoment.trans hP.absFirstMoment_le_one
  have hq := uniformPrawitzQ_mem a ht
  have hnd := normalizedThirdMoment_reciprocal_index_bound hP hn hr
  have hbase := hP.norm_marginalCharFun_pow_sub_exp_le_uniform_geometric
    (by omega : 0 < n)
    (show thirdAbsoluteMoment P + surrogateEta P ≤ thirdAbsoluteMoment P + 1 by linarith)
    le_rfl hq.1 hq.2 (hP.uniformPrawitz_profile_lower hn hr ht) hnd
    (uniformPrawitzReciprocal_le_one a)
  have hY : (n : ℝ) * (4 / thirdAbsoluteMoment P * t) ^ 2 = uniformPrawitzY a t := by
    simpa only [uniformPrawitzY, mul_pow, mul_assoc] using
      hP.normalizedThirdMoment_cutoff_identity (by omega : 0 < n) 4 t
  have hbase' :
      ‖marginalCharFun P (4 / thirdAbsoluteMoment P * t) ^ n -
        (Real.exp (-(n : ℝ) * (4 / thirdAbsoluteMoment P) ^ 2 * t ^ 2 / 2) : ℂ)‖ ≤
      min
        ((n : ℝ) * (thirdAbsoluteMoment P * |4 / thirdAbsoluteMoment P * t| ^ 3 / 6 +
          (4 / thirdAbsoluteMoment P * t) ^ 4 / 8) *
          Real.exp (-(1 - d) * uniformPrawitzY a t * q) *
          min 1 (exponentialAverageDecay (uniformPrawitzY a t * (1 / 2 - q)) + d))
        (uniformPrawitzModulus a t + uniformPrawitzGaussian a t) := by
    unfold uniformPrawitzModulus uniformPrawitzGaussian
    rw [← hY]
    dsimp only [d, q, a, uniformPrawitzReciprocal] at hbase ⊢
    simpa only [mul_pow, neg_mul, mul_assoc] using hbase
  apply hbase'.trans
  apply min_le_min _ le_rfl
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul_of_nonneg_right (hP.uniformPrawitz_error_bound hn hr ht)
      (Real.exp_pos _).le
  · exact le_min (by norm_num) (add_nonneg
      (exponentialAverageDecay_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hq.2)))
      (uniformPrawitzReciprocal_nonneg a))

theorem uniformPrawitzDifference_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ uniformPrawitzDifference a t := by
  have hq := uniformPrawitzQ_mem a ht
  have hd := uniformPrawitzReciprocal_nonneg a
  have hY : 0 ≤ uniformPrawitzY a t := sq_nonneg _
  have hphi := exponentialAverageDecay_nonneg (mul_nonneg hY (sub_nonneg.mpr hq.2))
  unfold uniformPrawitzDifference uniformPrawitzError uniformPrawitzModulus uniformPrawitzGaussian
  positivity

theorem uniformPrawitzDifference_le_error (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    uniformPrawitzDifference a t ≤ uniformPrawitzError a t := by
  have hq := uniformPrawitzQ_mem a ht
  have hd := uniformPrawitzReciprocal_nonneg a
  have hd1 := uniformPrawitzReciprocal_le_one a
  have hY : 0 ≤ uniformPrawitzY a t := sq_nonneg _
  have hE : 0 ≤ uniformPrawitzError a t := by unfold uniformPrawitzError; positivity
  have he : Real.exp (-(1 - uniformPrawitzReciprocal a) * uniformPrawitzY a t *
      uniformPrawitzQ a t) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have := mul_nonneg (mul_nonneg (sub_nonneg.mpr hd1) hY) hq.1
    nlinarith
  apply (min_le_left _ _).trans
  apply (mul_le_of_le_one_right (mul_nonneg hE (Real.exp_pos _).le) (min_le_left _ _)).trans
  exact mul_le_of_le_one_right hE he

theorem uniformPrawitzModulus_le_one (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    uniformPrawitzModulus a t ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have := mul_nonneg (show 0 ≤ uniformPrawitzY a t from sq_nonneg _) (uniformPrawitzQ_mem a ht).1
  nlinarith

@[fun_prop] theorem measurable_exponentialAverageDecay : Measurable exponentialAverageDecay := by
  unfold exponentialAverageDecay
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const (by fun_prop)

@[fun_prop] theorem measurable_uniformPrawitzModulus (a : ℝ) :
    Measurable (uniformPrawitzModulus a) := by
  unfold uniformPrawitzModulus uniformPrawitzY uniformPrawitzQ
  exact Real.continuous_exp.measurable.comp
    ((by fun_prop : Measurable (fun t : ℝ => -(4 * t / a) ^ 2)).mul
      (continuous_fourierProfileQ.measurable.comp (by fun_prop)))

@[fun_prop] theorem measurable_uniformPrawitzDifference (a : ℝ) :
    Measurable (uniformPrawitzDifference a) := by
  have hq : Measurable (uniformPrawitzQ a) :=
    continuous_fourierProfileQ.measurable.comp (by fun_prop)
  unfold uniformPrawitzDifference uniformPrawitzError uniformPrawitzGaussian uniformPrawitzY
  fun_prop

private theorem uniformPrawitzError_le_linear (a : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    uniformPrawitzError a t ≤
      (64 / (6 * a ^ 2) + 32 * uniformPrawitzReciprocal a / a ^ 4) * t := by
  have ht0 := ht.1
  have ht1 := ht.2
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have ht3 : t ^ 3 ≤ t := by nlinarith
  have ht4 : t ^ 4 ≤ t := by nlinarith [sq_nonneg (t ^ 2 - t)]
  have h1 := mul_le_mul_of_nonneg_left ht3 (show 0 ≤ 64 / (6 * a ^ 2) by positivity)
  have h2 := mul_le_mul_of_nonneg_left ht4
    (show 0 ≤ 32 * uniformPrawitzReciprocal a / a ^ 4 by
      have := uniformPrawitzReciprocal_nonneg a; positivity)
  unfold uniformPrawitzError uniformPrawitzY
  nlinarith [show (4 * t) * (4 * t / a) ^ 2 / 6 +
      uniformPrawitzReciprocal a * ((4 * t / a) ^ 2) ^ 2 / 8 =
      (64 / (6 * a ^ 2)) * t ^ 3 + (32 * uniformPrawitzReciprocal a / a ^ 4) * t ^ 4 by ring]

/-- Integrability of the low-frequency envelope follows from its cubic
vanishing, which cancels the kernel's simple singularity at zero. -/
theorem integrableOn_uniformPrawitzLow {a τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    IntegrableOn (fun t => ‖prawitzKernelK2 t‖ * uniformPrawitzDifference a t) (Ioc 0 τ) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_prawitzKernelK2_sub_I_div_bound_on_Ioo
  let C := 64 / (6 * a ^ 2) + 32 * uniformPrawitzReciprocal a / a ^ 4
  have hC : 0 ≤ C := by have := uniformPrawitzReciprocal_nonneg a; dsimp [C]; positivity
  refine IntegrableOn.mono_set ?_ (Ioc_subset_Ioc_right hτ.2)
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  refine (integrableOn_const (hs := by simp) (C := (M + 1 / Real.pi) * C)).mono'
    ((measurable_prawitzKernelK2.norm.mul (measurable_uniformPrawitzDifference a)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
    (uniformPrawitzDifference_nonneg a ht.1.le))]
  have ht0 := ht.1
  have ht1 := ht.2
  have hK : ‖prawitzKernelK2 t‖ ≤ M + 1 / (Real.pi * t) := by
    have hsplit : prawitzKernelK2 t =
        (prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)) +
          Complex.I / ((Real.pi * t : ℝ) : ℂ) := by ring
    calc
      ‖prawitzKernelK2 t‖ = ‖(prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)) +
          Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ := congrArg norm hsplit
      _ ≤ ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ +
          ‖Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ M + 1 / (Real.pi * t) := by
        rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (mul_pos Real.pi_pos ht.1)]
        exact add_le_add (hM t ht) le_rfl
  have hD := (uniformPrawitzDifference_le_error a ht.1.le).trans
    (uniformPrawitzError_le_linear a ⟨ht.1.le, ht.2.le⟩)
  calc
    _ ≤ (M + 1 / (Real.pi * t)) * (C * t) :=
      mul_le_mul hK hD (uniformPrawitzDifference_nonneg a ht.1.le) (by positivity)
    _ = (M * t + 1 / Real.pi) * C := by field_simp [ht0.ne', Real.pi_pos.ne']
    _ ≤ (M + 1 / Real.pi) * C := mul_le_mul_of_nonneg_right (by nlinarith) hC

/-- The high-frequency envelope is bounded by the integrable kernel away
from zero; the literal endpoint `t=1` is retained. -/
theorem integrableOn_uniformPrawitzHigh {a τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    IntegrableOn (fun t => ‖prawitzKernelK2 t‖ * uniformPrawitzModulus a t) (Ioc τ 1) := by
  have hK := integrableOn_prawitzTerm2 (default : ProbabilityMeasure ℝ) 0 0 hτ
  simp only [pow_zero, mul_one] at hK
  refine hK.mono' ((measurable_prawitzKernelK2.norm.mul
    (measurable_uniformPrawitzModulus a)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
    (show 0 ≤ uniformPrawitzModulus a t from (Real.exp_pos _).le))]
  exact mul_le_of_le_one_right (norm_nonneg _) (uniformPrawitzModulus_le_one a (hτ.1.trans ht.1).le)

theorem integrableOn_uniformPrawitzNormal {a τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    IntegrableOn (fun t => ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
      uniformPrawitzGaussian a t) (Ioc 0 τ) := by
  convert integrableOn_prawitzTerm3 1 (4 / a) hτ using 1
  ext t
  unfold uniformPrawitzGaussian uniformPrawitzY
  congr 2
  ring

/-- The normalized cutoff gives the Gaussian factor exactly, with no
rounding or inequality. -/
theorem StandardizedLaw.gaussian_eq_uniformPrawitzGaussian
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    Real.exp (-(n : ℝ) * (4 / thirdAbsoluteMoment P) ^ 2 * t ^ 2 / 2) =
      uniformPrawitzGaussian (normalizedThirdMoment P n) t := by
  unfold uniformPrawitzGaussian uniformPrawitzY
  rw [← hP.normalizedThirdMoment_cutoff_identity hn 4 t]
  congr 1
  ring

/-- All sample sizes `n ≥ 40` and moments `rho ≥ 37/20` are reduced to one
explicit scalar integral at the actual ratio `a = rho / sqrt n`. This is a
proved analytic reduction; a bound on `uniformPrawitzCap` remains separate. -/
theorem StandardizedLaw.normalizedScore_le_uniformPrawitzCap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {n : ℕ} (hn : 40 ≤ n)
    (hr : (37 / 20 : ℝ) ≤ thirdAbsoluteMoment P)
    (ha4 : normalizedThirdMoment P n ≤ 4 / 3) :
    normalizedScore P n ≤ uniformPrawitzCap (normalizedThirdMoment P n) := by
  have hn0 : 0 < n := by omega
  let a := normalizedThirdMoment P n
  let τ := uniformPrawitzTau a
  let c := 4 / thirdAbsoluteMoment P
  have ha : 0 < a := hP.normalizedThirdMoment_pos hn0
  have hc : 0 < c := div_pos (by norm_num) hP.thirdAbsoluteMoment_pos
  have hτ : τ ∈ Ioc (0 : ℝ) 1 := uniformPrawitzTau_mem ha ha4
  have hL :
      (∫ t in Ioc 0 τ, ‖prawitzKernelK2 t‖ *
        ‖marginalCharFun P (c * t) ^ n - (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖) ≤
      ∫ t in Ioc 0 τ, ‖prawitzKernelK2 t‖ * uniformPrawitzDifference a t := by
    apply setIntegral_mono_on (hP.integrableOn_prawitzTerm1 n hc hτ)
      (integrableOn_uniformPrawitzLow hτ) measurableSet_Ioc
    intro t ht
    exact mul_le_mul_of_nonneg_left
      (hP.norm_marginalCharFun_pow_sub_exp_le_uniformPrawitzDifference hn hr ht.1.le)
      (norm_nonneg _)
  have hH :
      (∫ t in Ioc τ 1, ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c * t)‖ ^ n) ≤
      ∫ t in Ioc τ 1, ‖prawitzKernelK2 t‖ * uniformPrawitzModulus a t := by
    apply setIntegral_mono_on (integrableOn_prawitzTerm2 P n c hτ)
      (integrableOn_uniformPrawitzHigh hτ) measurableSet_Ioc
    intro t ht
    have h := hP.norm_marginalCharFun_pow_le_uniformPrawitzModulus hn hr (hτ.1.trans ht.1).le
    rw [norm_pow] at h
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have hN :
      (∫ t in Ioc 0 τ, ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
        Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2)) =
      ∫ t in Ioc 0 τ, ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
        uniformPrawitzGaussian a t := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    dsimp only [c, a]
    rw [hP.gaussian_eq_uniformPrawitzGaussian hn0 t]
  have hT :
      (Real.exp (-((n : ℝ) * c ^ 2 * τ ^ 2 / 2)) *
        (1 / ((n : ℝ) * c ^ 2 * τ ^ 2 / 2) -
          1 / ((n : ℝ) * c ^ 2 * τ ^ 2 / 2 + 1) ^ 2)) / (2 * Real.pi) =
      uniformPrawitzTail a := by
    unfold uniformPrawitzTail
    change _ = Real.exp (-(uniformPrawitzY a τ / 2)) *
      (1 / (uniformPrawitzY a τ / 2) - 1 / (uniformPrawitzY a τ / 2 + 1) ^ 2) / (2 * Real.pi)
    have hid : (n : ℝ) * c ^ 2 * τ ^ 2 = uniformPrawitzY a τ :=
      hP.normalizedThirdMoment_cutoff_identity hn0 4 τ
    rw [hid]
  have htotal := hP.kolmogorovDistance_le_prawitzSharpened hn0 hc hτ
  unfold prawitzSharpenedBound at htotal
  dsimp only at htotal
  rw [hN, hT] at htotal
  rw [hP.normalizedScore_eq_distance_div_normalizedThirdMoment]
  unfold uniformPrawitzCap
  apply div_le_div_of_nonneg_right _ ha.le
  exact htotal.trans (add_le_add (add_le_add (add_le_add hL hH) le_rfl) le_rfl)

end BerryEsseen
