module

public import BerryEsseen.Analysis.BernoulliRhoBounds
public import BerryEsseen.Certificates.BinaryMomentCerts
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp

/-!
# Standardized binary fourth and fifth moments (`j:local:entry201:m4lower`)

This file formalizes the standardized binary fourth- and fifth-moment functions
`m4Binary s = 1 / s - 3` and `e5Binary s = (1 - 4 * s + 2 * s^2) / s^(3/2)` from
`sections/acquisition.tex` (`j:local:re:moments`, `j:local:entry201:m4lower`),
proves their exact identification with the conditional-mean two-point law, and
uses the certified derivative polynomial `CERT-ATLAS-A7-E5-DERIV-NEG` (`C57`) to
establish strict monotonicity on `(0, 1/4]` together with the resulting cell
enclosures.

Probabilistic expectations `μ_4 = E[X^4]` and `η_5 = E[|X|^5]` for a general
standardized law are not identified with their conditional-pricing lower bounds
here; the cell lower-bound bridges keep the pricing inequalities explicit while
supplying the pointwise quartic and signwise quintic tangent-convexity identities
used in `Lemma j:local:re:pricing`.
-/

@[expose] public section

noncomputable section

namespace BerryEsseen

/-- Standardized two-point fourth moment `B_4^*(s) = 1 / s - 3` as a function of
`s = p * (1 - p)` (`sections/acquisition.tex`, line 282 & eq. `j:local:entry201:m4lower`). -/
def m4Binary (s : ℝ) : ℝ :=
  1 / s - 3

/-- Standardized two-point fifth absolute moment
`B_5^*(s) = (1 - 4 * s + 2 * s^2) / s^(3/2)` as a function of `s = p * (1 - p)`
(`sections/acquisition.tex`, line 283 & eq. `j:local:entry201:m4lower`). -/
def e5Binary (s : ℝ) : ℝ :=
  (1 - 4 * s + 2 * s ^ 2) / s ^ (3 / 2 : ℝ)

/-! ## Half-integer power identities and two-point law moments -/

/-- For `0 ≤ x`, `x^(3/2) = x * sqrt x`. -/
theorem rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [Real.zero_rpow (by norm_num), zero_mul]
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hexp : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]

/-- For `0 ≤ x`, `x^(5/2) = x^2 * sqrt x`. -/
theorem rpow_five_halves_eq_sq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [Real.zero_rpow (by norm_num)]
    norm_num
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hexp : (5 / 2 : ℝ) = ((2 : ℕ) : ℝ) + (1 / 2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_add hpos, Real.rpow_natCast, Real.sqrt_eq_rpow]

/-- Exact fourth moment of the centered two-point conditional-mean law placing
mass `1 - p` at `-sqrt(v * p / (1 - p))` and mass `p` at `sqrt(v * (1 - p) / p)`
(`v = 1 - theta ≥ 0`). -/
theorem twoPoint_fourthMoment_eq_m4Binary {p v : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hv : 0 ≤ v) :
    (1 - p) * (-Real.sqrt (v * p / (1 - p))) ^ 4 +
      p * (Real.sqrt (v * (1 - p) / p)) ^ 4 =
      v ^ 2 * m4Binary (p * (1 - p)) := by
  have hp0 : 0 < p := hp.1
  have hq0 : 0 < 1 - p := sub_pos.mpr hp.2
  have ha0 : 0 ≤ v * p / (1 - p) := div_nonneg (mul_nonneg hv hp0.le) hq0.le
  have ha1 : 0 ≤ v * (1 - p) / p := div_nonneg (mul_nonneg hv hq0.le) hp0.le
  have hpow4 : ∀ y : ℝ, 0 ≤ y → (Real.sqrt y) ^ 4 = y ^ 2 := by
    intro y hy
    calc
      (Real.sqrt y) ^ 4 = ((Real.sqrt y) ^ 2) ^ 2 := by ring
      _ = y ^ 2 := by rw [Real.sq_sqrt hy]
  have hneg4 : (-Real.sqrt (v * p / (1 - p))) ^ 4 =
      (Real.sqrt (v * p / (1 - p))) ^ 4 := by ring
  rw [hneg4, hpow4 _ ha0, hpow4 _ ha1]
  unfold m4Binary
  field_simp [hp0.ne', hq0.ne']
  ring

/-- Exact fifth absolute moment of the centered two-point conditional-mean law
placing mass `1 - p` at `-sqrt(v * p / (1 - p))` and mass `p` at
`sqrt(v * (1 - p) / p)` (`v = 1 - theta ≥ 0`). At `v = 1`, this identifies
`e5Binary (p * (1 - p))` as the fifth absolute moment of the standardized
two-point Bernoulli law. -/
theorem twoPoint_fifthAbsMoment_eq_e5Binary {p v : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hv : 0 ≤ v) :
    (1 - p) * |-Real.sqrt (v * p / (1 - p))| ^ 5 +
      p * |Real.sqrt (v * (1 - p) / p)| ^ 5 =
      v ^ (5 / 2 : ℝ) * e5Binary (p * (1 - p)) := by
  have hp0 : 0 < p := hp.1
  have hq0 : 0 < 1 - p := sub_pos.mpr hp.2
  have hs0 : 0 < p * (1 - p) := mul_pos hp0 hq0
  have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hsq_pos : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr hq0
  rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [Real.sqrt_div (mul_nonneg hv hp0.le), Real.sqrt_mul hv,
    Real.sqrt_div (mul_nonneg hv hq0.le), Real.sqrt_mul hv]
  unfold e5Binary
  rw [rpow_five_halves_eq_sq_mul_sqrt hv, rpow_three_halves_eq_mul_sqrt hs0.le,
    Real.sqrt_mul hp0.le]
  have hsp2 : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp0.le
  have hsq2 : (Real.sqrt (1 - p)) ^ 2 = 1 - p := Real.sq_sqrt hq0.le
  have hsv2 : (Real.sqrt v) ^ 2 = v := Real.sq_sqrt hv
  have hlhs0 : (1 - p) * (Real.sqrt v * Real.sqrt p / Real.sqrt (1 - p)) ^ 5 =
      v ^ 2 * Real.sqrt v * p ^ 4 /
        (p * (1 - p) * (Real.sqrt p * Real.sqrt (1 - p))) := by
    calc
      (1 - p) * (Real.sqrt v * Real.sqrt p / Real.sqrt (1 - p)) ^ 5 =
          (Real.sqrt (1 - p)) ^ 2 *
            (Real.sqrt v * Real.sqrt p / Real.sqrt (1 - p)) ^ 5 := by rw [hsq2]
      _ = ((Real.sqrt v) ^ 2) ^ 2 * Real.sqrt v * ((Real.sqrt p) ^ 2) ^ 4 /
            ((Real.sqrt p) ^ 2 * (Real.sqrt (1 - p)) ^ 2 *
              (Real.sqrt p * Real.sqrt (1 - p))) := by
          field_simp [hsp_pos.ne', hsq_pos.ne']
      _ = v ^ 2 * Real.sqrt v * p ^ 4 /
            (p * (1 - p) * (Real.sqrt p * Real.sqrt (1 - p))) := by
          rw [hsv2, hsp2, hsq2]
  have hlhs1 : p * (Real.sqrt v * Real.sqrt (1 - p) / Real.sqrt p) ^ 5 =
      v ^ 2 * Real.sqrt v * (1 - p) ^ 4 /
        (p * (1 - p) * (Real.sqrt p * Real.sqrt (1 - p))) := by
    calc
      p * (Real.sqrt v * Real.sqrt (1 - p) / Real.sqrt p) ^ 5 =
          (Real.sqrt p) ^ 2 *
            (Real.sqrt v * Real.sqrt (1 - p) / Real.sqrt p) ^ 5 := by rw [hsp2]
      _ = ((Real.sqrt v) ^ 2) ^ 2 * Real.sqrt v * ((Real.sqrt (1 - p)) ^ 2) ^ 4 /
            ((Real.sqrt p) ^ 2 * (Real.sqrt (1 - p)) ^ 2 *
              (Real.sqrt p * Real.sqrt (1 - p))) := by
          field_simp [hsp_pos.ne', hsq_pos.ne']
      _ = v ^ 2 * Real.sqrt v * (1 - p) ^ 4 /
            (p * (1 - p) * (Real.sqrt p * Real.sqrt (1 - p))) := by
          rw [hsv2, hsp2, hsq2]
  rw [hlhs0, hlhs1]
  have hp4 : p ^ 4 + (1 - p) ^ 4 =
      1 - 4 * (p * (1 - p)) + 2 * (p * (1 - p)) ^ 2 := by ring
  field_simp [hp0.ne', hq0.ne', hsp_pos.ne', hsq_pos.ne']
  linear_combination v ^ 2 * Real.sqrt v * hp4

/-- Exact relation `e_B = r_B * (1 - 4 * s + 2 * s^2) / (s * (1 - 2 * s))`
recorded at `sections/acquisition.tex` line 463 (`s = p * (1 - p)`). -/
theorem e5Binary_eq_rhoB_mul_div {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    e5Binary (p * (1 - p)) =
      rhoB p * (1 - 4 * (p * (1 - p)) + 2 * (p * (1 - p)) ^ 2) /
        ((p * (1 - p)) * (1 - 2 * p * (1 - p))) := by
  have hs0 : 0 < p * (1 - p) := mul_one_sub_pos_of_mem_Ioo hp
  have hsqrt : 0 < Real.sqrt (p * (1 - p)) := sqrt_mul_one_sub_pos_of_mem_Ioo hp
  have h12s : 1 - p * (1 - p) * 2 ≠ 0 := by linarith [one_sub_two_mul_self_sub_pos p]
  unfold e5Binary rhoB
  rw [rpow_three_halves_eq_mul_sqrt hs0.le]
  field_simp [hs0.ne', hsqrt.ne', h12s]

/-! ## Values at `s = 1 / 4`, certified derivative, and strict monotonicity -/

/-- Symmetric-Bernoulli value `m4Binary (1 / 4) = 1`. -/
theorem m4Binary_one_fourth :
    m4Binary (1 / 4 : ℝ) = 1 := by
  unfold m4Binary
  norm_num

/-- Symmetric-Bernoulli value `e5Binary (1 / 4) = 1`. -/
theorem e5Binary_one_fourth :
    e5Binary (1 / 4 : ℝ) = 1 := by
  unfold e5Binary
  rw [rpow_three_halves_eq_mul_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  rw [hsqrt]
  norm_num

/-- `m4Binary` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_m4Binary :
    StrictAntiOn m4Binary (Set.Ioi (0 : ℝ)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  unfold m4Binary
  have hdiv : 1 / s₂ < 1 / s₁ := one_div_lt_one_div_of_lt hs₁ hlt
  linarith [hdiv]

/-- For every `s ∈ (0, 1/4]`, `1 ≤ m4Binary s`. -/
theorem one_le_m4Binary_of_mem_Ioc {s : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 4 : ℝ)) :
    1 ≤ m4Binary s := by
  rw [← m4Binary_one_fourth]
  exact strictAntiOn_m4Binary.antitoneOn hs.1 (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioi 0) hs.2

/-- Laurent-power decomposition of `e5Binary` on `(0, ∞)`. -/
theorem e5Binary_eq_rpow_sum {s : ℝ} (hs : 0 < s) :
    e5Binary s =
      s ^ (-3 / 2 : ℝ) - 4 * s ^ (-1 / 2 : ℝ) + 2 * s ^ (1 / 2 : ℝ) := by
  unfold e5Binary
  have hs32 : 0 < s ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hs _
  rw [div_eq_iff hs32.ne']
  calc
    1 - 4 * s + 2 * s ^ 2 =
        s ^ ((-3 / 2 : ℝ) + (3 / 2 : ℝ)) -
          4 * s ^ ((-1 / 2 : ℝ) + (3 / 2 : ℝ)) +
          2 * s ^ ((1 / 2 : ℝ) + (3 / 2 : ℝ)) := by
      have h0 : (-3 / 2 : ℝ) + (3 / 2 : ℝ) = 0 := by norm_num
      have h1 : (-1 / 2 : ℝ) + (3 / 2 : ℝ) = 1 := by norm_num
      have h2 : (1 / 2 : ℝ) + (3 / 2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [h0, h1, h2, Real.rpow_zero, Real.rpow_one, Real.rpow_natCast]
    _ = (s ^ (-3 / 2 : ℝ) - 4 * s ^ (-1 / 2 : ℝ) + 2 * s ^ (1 / 2 : ℝ)) *
          s ^ (3 / 2 : ℝ) := by
      rw [Real.rpow_add hs, Real.rpow_add hs, Real.rpow_add hs]
      ring

/-- Exact derivative of `e5Binary` for `0 < s`:
`(d / ds) e5Binary s = -certAtlasA7E5DerivNegPoly s / s^(5/2)`. -/
theorem hasDerivAt_e5Binary {s : ℝ} (hs : 0 < s) :
    HasDerivAt e5Binary (-certAtlasA7E5DerivNegPoly s / s ^ (5 / 2 : ℝ)) s := by
  have hg1 := Real.hasDerivAt_rpow_const (x := s) (p := -3 / 2) (Or.inl hs.ne')
  have hg2 := (Real.hasDerivAt_rpow_const (x := s) (p := -1 / 2) (Or.inl hs.ne')).const_mul 4
  have hg3 := (Real.hasDerivAt_rpow_const (x := s) (p := 1 / 2) (Or.inl hs.ne')).const_mul 2
  have hg := (hg1.sub hg2).add hg3
  have hd_eq : (-3 / 2 : ℝ) * s ^ ((-3 / 2 : ℝ) - 1) -
      4 * ((-1 / 2 : ℝ) * s ^ ((-1 / 2 : ℝ) - 1)) +
      2 * ((1 / 2 : ℝ) * s ^ ((1 / 2 : ℝ) - 1)) =
      -certAtlasA7E5DerivNegPoly s / s ^ (5 / 2 : ℝ) := by
    have hs52 : 0 < s ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hs _
    rw [eq_div_iff hs52.ne']
    calc
      ((-3 / 2 : ℝ) * s ^ ((-3 / 2 : ℝ) - 1) -
          4 * ((-1 / 2 : ℝ) * s ^ ((-1 / 2 : ℝ) - 1)) +
          2 * ((1 / 2 : ℝ) * s ^ ((1 / 2 : ℝ) - 1))) * s ^ (5 / 2 : ℝ) =
          (-3 / 2 : ℝ) * (s ^ ((-3 / 2 : ℝ) - 1) * s ^ (5 / 2 : ℝ)) +
            2 * (s ^ ((-1 / 2 : ℝ) - 1) * s ^ (5 / 2 : ℝ)) +
            (s ^ ((1 / 2 : ℝ) - 1) * s ^ (5 / 2 : ℝ)) := by ring
      _ = (-3 / 2 : ℝ) * s ^ (((-3 / 2 : ℝ) - 1) + (5 / 2 : ℝ)) +
            2 * s ^ (((-1 / 2 : ℝ) - 1) + (5 / 2 : ℝ)) +
            s ^ (((1 / 2 : ℝ) - 1) + (5 / 2 : ℝ)) := by
          rw [← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_add hs]
      _ = -certAtlasA7E5DerivNegPoly s := by
          have h0 : ((-3 / 2 : ℝ) - 1) + (5 / 2 : ℝ) = 0 := by norm_num
          have h1 : ((-1 / 2 : ℝ) - 1) + (5 / 2 : ℝ) = 1 := by norm_num
          have h2 : ((1 / 2 : ℝ) - 1) + (5 / 2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
          rw [h0, h1, h2, Real.rpow_zero, Real.rpow_one, Real.rpow_natCast]
          unfold certAtlasA7E5DerivNegPoly
          ring
  rw [hd_eq] at hg
  have hev : e5Binary =ᶠ[nhds s]
      fun y : ℝ => y ^ (-3 / 2 : ℝ) - 4 * y ^ (-1 / 2 : ℝ) + 2 * y ^ (1 / 2 : ℝ) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) (fun _ hy => e5Binary_eq_rpow_sum hy)
  exact hg.congr_of_eventuallyEq hev

/-- From `CERT-ATLAS-A7-E5-DERIV-NEG` (`C57`), `deriv e5Binary s < 0` for every
`s ∈ (0, 1/4]`. -/
theorem deriv_e5Binary_neg_of_mem_Ioc {s : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 4 : ℝ)) :
    deriv e5Binary s < 0 := by
  rw [(hasDerivAt_e5Binary hs.1).deriv]
  have hnum : 0 < certAtlasA7E5DerivNegPoly s :=
    certAtlasA7E5DerivNeg_pos ⟨hs.1.le, hs.2⟩
  have hden : 0 < s ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hs.1 _
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden

/-- Mathematical consequence of `CERT-ATLAS-A7-E5-DERIV-NEG` (`C57`):
`e5Binary` is strictly decreasing on `(0, 1/4]`. -/
theorem strictAntiOn_e5Binary :
    StrictAntiOn e5Binary (Set.Ioc (0 : ℝ) (1 / 4 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (1 / 4)) ?_ ?_
  · intro s hs
    exact (hasDerivAt_e5Binary hs.1).continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    intro s hs
    exact deriv_e5Binary_neg_of_mem_Ioc ⟨hs.1, hs.2.le⟩

/-- For every `s ∈ (0, 1/4]`, `1 ≤ e5Binary s` (attained at `s = 1/4`). -/
theorem one_le_e5Binary_of_mem_Ioc {s : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 4 : ℝ)) :
    1 ≤ e5Binary s := by
  rw [← e5Binary_one_fourth]
  exact strictAntiOn_e5Binary.antitoneOn hs ⟨by norm_num, le_refl _⟩ hs.2

/-- Strict positivity `0 < e5Binary s` for `s ∈ (0, 1/4]`. -/
theorem e5Binary_pos_of_mem_Ioc {s : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 4 : ℝ)) :
    0 < e5Binary s :=
  lt_of_lt_of_le zero_lt_one (one_le_e5Binary_of_mem_Ioc hs)

/-- `e5Binary` is **not** strictly decreasing on all of `(0, ∞)` (`e5Binary 1 = -1`
whereas `e5Binary 4 = 17 / 8`), confirming that an upper domain restriction is
essential in `strictAntiOn_e5Binary`. -/
theorem not_strictAntiOn_e5Binary_Ioi :
    ¬ StrictAntiOn e5Binary (Set.Ioi (0 : ℝ)) := by
  intro h
  have h1 : e5Binary 1 = -1 := by
    unfold e5Binary
    rw [Real.one_rpow]
    norm_num
  have h4 : e5Binary 4 = 17 / 8 := by
    unfold e5Binary
    rw [rpow_three_halves_eq_mul_sqrt (by norm_num : (0 : ℝ) ≤ 4)]
    have hs4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hs4]
    norm_num
  have hlt := h (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (4 : ℝ) ∈ Set.Ioi 0) (by norm_num : (1 : ℝ) < 4)
  rw [h1, h4] at hlt
  norm_num at hlt

/-! ## Tangent convexity identities and whole-cell moment enclosures -/

/-- Exact sum-of-squares quartic tangent identity (`Lemma j:local:re:pricing`, `j = 4`):
`x^4 - v^4 - 4 * v^3 * (x - v) = (x - v)^2 * ((x + v)^2 + 2 * v^2)`. -/
theorem quartic_sub_tangent_sos (x v : ℝ) :
    x ^ 4 - v ^ 4 - 4 * v ^ 3 * (x - v) =
      (x - v) ^ 2 * ((x + v) ^ 2 + 2 * v ^ 2) := by
  ring

/-- Pointwise quartic tangent lower bound valid for all real `x, v`. -/
theorem pow_four_ge_tangent (x v : ℝ) :
    v ^ 4 + 4 * v ^ 3 * (x - v) ≤ x ^ 4 := by
  have hnonneg : 0 ≤ (x - v) ^ 2 * ((x + v) ^ 2 + 2 * v ^ 2) := by positivity
  linarith [quartic_sub_tangent_sos x v, hnonneg]

/-- Exact quintic tangent factorization (`Lemma j:local:re:pricing`, `j = 5`):
`x^5 - a^5 - 5 * a^4 * (x - a) = (x - a)^2 * (x^3 + 2 * a * x^2 + 3 * a^2 * x + 4 * a^3)`. -/
theorem quintic_sub_tangent_factor (x a : ℝ) :
    x ^ 5 - a ^ 5 - 5 * a ^ 4 * (x - a) =
      (x - a) ^ 2 * (x ^ 3 + 2 * a * x ^ 2 + 3 * a ^ 2 * x + 4 * a ^ 3) := by
  ring

/-- Pointwise quintic tangent lower bound on `[0, ∞)` (`x = |X| ≥ 0`, `a = |V| ≥ 0`). -/
theorem pow_five_ge_tangent_of_nonneg {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    a ^ 5 + 5 * a ^ 4 * (x - a) ≤ x ^ 5 := by
  have hnonneg : 0 ≤ (x - a) ^ 2 * (x ^ 3 + 2 * a * x ^ 2 + 3 * a ^ 2 * x + 4 * a ^ 3) := by
    positivity
  linarith [quintic_sub_tangent_factor x a, hnonneg]

/-- Variance product `p ↦ p * (1 - p)` is nondecreasing on `(-∞, 1/2]`. -/
theorem mul_one_sub_mono_of_le_half {p₁ p₂ : ℝ}
    (hp : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1 / 2) :
    p₁ * (1 - p₁) ≤ p₂ * (1 - p₂) := by
  have hid : p₂ * (1 - p₂) - p₁ * (1 - p₁) = (p₂ - p₁) * (1 - p₁ - p₂) := by ring
  have hprod : 0 ≤ (p₂ - p₁) * (1 - p₁ - p₂) :=
    mul_nonneg (sub_nonneg.mpr hp) (by linarith)
  linarith [hid, hprod]

/-- On `p ∈ [l, u] ⊆ (0, 1/2]`, the binary ceilings `m4Binary (l * (1 - l))` and
`e5Binary (l * (1 - l))` dominate `m4Binary (p * (1 - p))` and `e5Binary (p * (1 - p))`
(`sections/acquisition.tex`, line 283), while `m4Binary (u * (1 - u))` and
`e5Binary (u * (1 - u))` bound them from below (`j:local:entry201:m4lower`). -/
theorem binaryHigherMoments_enclosure_of_le_half {l u p : ℝ}
    (hl : 0 < l) (hu : u ≤ 1 / 2) (hp : p ∈ Set.Icc l u) :
    m4Binary (u * (1 - u)) ≤ m4Binary (p * (1 - p)) ∧
      m4Binary (p * (1 - p)) ≤ m4Binary (l * (1 - l)) ∧
      e5Binary (u * (1 - u)) ≤ e5Binary (p * (1 - p)) ∧
      e5Binary (p * (1 - p)) ≤ e5Binary (l * (1 - l)) := by
  have hp_pos : 0 < p := lt_of_lt_of_le hl hp.1
  have hu_pos : 0 < u := lt_of_lt_of_le hp_pos hp.2
  have hsl : 0 < l * (1 - l) := mul_pos hl (by linarith [hp.1, hp.2, hu])
  have hsp : 0 < p * (1 - p) := mul_pos hp_pos (by linarith [hp.2, hu])
  have hsu : 0 < u * (1 - u) := mul_pos hu_pos (by linarith [hu])
  have hsl_p : l * (1 - l) ≤ p * (1 - p) :=
    mul_one_sub_mono_of_le_half hp.1 (hp.2.trans hu)
  have hsp_u : p * (1 - p) ≤ u * (1 - u) :=
    mul_one_sub_mono_of_le_half hp.2 hu
  have hsu_q : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact strictAntiOn_m4Binary.antitoneOn hsp hsu hsp_u
  · exact strictAntiOn_m4Binary.antitoneOn hsl hsp hsl_p
  · exact strictAntiOn_e5Binary.antitoneOn ⟨hsp, hsp_u.trans hsu_q⟩ ⟨hsu, hsu_q⟩ hsp_u
  · exact strictAntiOn_e5Binary.antitoneOn ⟨hsl, (hsl_p.trans hsp_u).trans hsu_q⟩
      ⟨hsp, hsp_u.trans hsu_q⟩ hsl_p

/-- Symmetrically, on `p ∈ [l, u] ⊆ [1/2, 1)`, `p * (1 - p)` is nonincreasing, so
`m4Binary (l * (1 - l))` and `e5Binary (l * (1 - l))` bound from below while
`m4Binary (u * (1 - u))` and `e5Binary (u * (1 - u))` bound from above. -/
theorem binaryHigherMoments_enclosure_of_ge_half {l u p : ℝ}
    (hl : 1 / 2 ≤ l) (hu : u < 1) (hp : p ∈ Set.Icc l u) :
    m4Binary (l * (1 - l)) ≤ m4Binary (p * (1 - p)) ∧
      m4Binary (p * (1 - p)) ≤ m4Binary (u * (1 - u)) ∧
      e5Binary (l * (1 - l)) ≤ e5Binary (p * (1 - p)) ∧
      e5Binary (p * (1 - p)) ≤ e5Binary (u * (1 - u)) := by
  have hsymm : ∀ q : ℝ, (1 - q) * (1 - (1 - q)) = q * (1 - q) := fun q => by ring
  have h := binaryHigherMoments_enclosure_of_le_half (l := 1 - u) (u := 1 - l) (p := 1 - p)
    (sub_pos.mpr hu) (by linarith [hl]) ⟨by linarith [hp.2], by linarith [hp.1]⟩
  simpa only [hsymm] using h

/-- Monotonic cell lower bound for the fourth moment (`j:local:entry201:m4lower`,
first inequality): for `0 < s ≤ s_u ≤ 1/4` and `theta ≤ Theta ≤ 1`, given the
explicit conditional-pricing bounds `1 ≤ mu4` and `(1 - theta)^2 * m4Binary s ≤ mu4`,
one obtains `max 1 ((1 - Theta)^2 * m4Binary s_u) ≤ mu4`. -/
theorem mu4_ge_m4LowerBound_of_pricing {s s_u theta Theta mu4 : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) s_u)
    (hsu : s_u ≤ 1 / 4)
    (hth : theta ≤ Theta)
    (hTheta : Theta ≤ 1)
    (hmu4_one : 1 ≤ mu4)
    (hpricing : (1 - theta) ^ 2 * m4Binary s ≤ mu4) :
    max 1 ((1 - Theta) ^ 2 * m4Binary s_u) ≤ mu4 := by
  refine max_le hmu4_one ?_
  have hsu_pos : 0 < s_u := lt_of_lt_of_le hs.1 hs.2
  have hm4_le : m4Binary s_u ≤ m4Binary s :=
    strictAntiOn_m4Binary.antitoneOn hs.1 hsu_pos hs.2
  have hm4_pos : 0 ≤ m4Binary s_u :=
    zero_le_one.trans (one_le_m4Binary_of_mem_Ioc ⟨hsu_pos, hsu⟩)
  have hsq : (1 - Theta) ^ 2 ≤ (1 - theta) ^ 2 := by
    have hdiff : (1 - theta) ^ 2 - (1 - Theta) ^ 2 =
        (Theta - theta) * (2 - theta - Theta) := by ring
    have hprod : 0 ≤ (Theta - theta) * (2 - theta - Theta) :=
      mul_nonneg (sub_nonneg.mpr hth) (by linarith)
    linarith [hdiff, hprod]
  have hprod : (1 - Theta) ^ 2 * m4Binary s_u ≤ (1 - theta) ^ 2 * m4Binary s :=
    mul_le_mul hsq hm4_le hm4_pos (sq_nonneg _)
  exact hprod.trans hpricing

/-- Monotonic cell lower bound for the fifth absolute moment (`j:local:entry201:m4lower`,
second inequality): for `0 < s ≤ s_u ≤ 1/4` and `theta ≤ Theta ≤ 1`, given the
explicit conditional-pricing bound `(1 - theta)^(5/2) * e5Binary s ≤ eta5`,
one obtains `(1 - Theta)^(5/2) * e5Binary s_u ≤ eta5`. -/
theorem eta5_ge_e5LowerBound_of_pricing {s s_u theta Theta eta5 : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) s_u)
    (hsu : s_u ≤ 1 / 4)
    (hth : theta ≤ Theta)
    (hTheta : Theta ≤ 1)
    (hpricing : (1 - theta) ^ (5 / 2 : ℝ) * e5Binary s ≤ eta5) :
    (1 - Theta) ^ (5 / 2 : ℝ) * e5Binary s_u ≤ eta5 := by
  have hsu_pos : 0 < s_u := lt_of_lt_of_le hs.1 hs.2
  have he5_le : e5Binary s_u ≤ e5Binary s :=
    strictAntiOn_e5Binary.antitoneOn ⟨hs.1, hs.2.trans hsu⟩ ⟨hsu_pos, hsu⟩ hs.2
  have he5_nonneg : 0 ≤ e5Binary s_u :=
    (e5Binary_pos_of_mem_Ioc ⟨hsu_pos, hsu⟩).le
  have hrpow : (1 - Theta) ^ (5 / 2 : ℝ) ≤ (1 - theta) ^ (5 / 2 : ℝ) :=
    Real.rpow_le_rpow (sub_nonneg.mpr hTheta) (by linarith) (by norm_num)
  have hprod : (1 - Theta) ^ (5 / 2 : ℝ) * e5Binary s_u ≤
      (1 - theta) ^ (5 / 2 : ℝ) * e5Binary s :=
    mul_le_mul hrpow he5_le he5_nonneg (Real.rpow_nonneg (by linarith) _)
  exact hprod.trans hpricing

end BerryEsseen
