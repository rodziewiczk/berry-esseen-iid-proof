module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fourth-Power Response on Two Disks (`j:finite:disk-response`)

Formalizes Lemma `j:finite:disk-response` and the convex excess-cell remainder bounds of
Section `j:finite:n4physical` (`main.tex`, lines 2467–2618):

Let `0 ≤ A ≤ 1`, `0 ≤ E`, and `g, ψ : ℂ` satisfy `‖g‖ ≤ A`, `‖ψ‖ ≤ 1`, and `‖ψ - g‖ ≤ E`.
Put `δ = ψ - g` and `ℛ = ψ ^ 4 - g ^ 4 - 4 * g ^ 3 * δ`. Then:

1. **Bound `B₁` (`norm_twoDiskRemainder_le_B1`):**
   `‖ℛ‖ ≤ E ^ 2 * (p ^ 2 + 2 * p * A + 3 * A ^ 2)` where `p = min 1 (A + E)`.
2. **Bound `B₂` (`norm_twoDiskRemainder_le_B2`):**
   `‖ℛ‖ ≤ v * (4 * A ^ 2 + 2 - v)` where `v = min (E ^ 2) (2 * A ^ 2 + 1)`.
3. **Bound `B₃` (`norm_twoDiskRemainder_le_B3`):**
   `‖ℛ‖ ≤ max (twoDiskColBound A E) (twoDiskCircBound A E)` (`B_3 = max{B_col, B_circ}`).
4. **Complete fourth-power differences (`norm_pow_four_sub_le_factor`, `norm_pow_four_sub_le_const`):**
   `‖ψ ^ 4 - g ^ 4‖ ≤ E * (p ^ 3 + p ^ 2 * A + p * A ^ 2 + A ^ 3)` and
   `‖ψ ^ 4 - g ^ 4‖ ≤ p ^ 4 + A ^ 4`.
5. **Convex excess-cell frequency assembly (`abs_re_sum_fourthPowerResponse_le`, `convexOn_R2_sum`):**
   Freezing `p_j = min 1 (a_j + max (e_j L) (e_j U))` across an excess cell `η ∈ [L, U]` yields
   convex quadratic/affine/constant per-frequency bounds whose `‖κ_j‖`-weighted sum `R₂(η)` is
   convex on `[L, U]` and bounds the combined retained/unretained fourth-power remainder
   (`main.tex`, lines 2593–2616).
-/

@[expose] public section

noncomputable section

open Set

namespace BerryEsseen

/-! ## 1. Exact Definitions of `ℛ`, `B₁`, `B₂`, `B_col`, `B_circ`, and `B₃` -/

/-- Fourth-power Taylor remainder `ℛ(g, ψ) = ψ^4 - g^4 - 4 g^3 (ψ - g)` (`main.tex`, line 2476). -/
def twoDiskRemainder (g ψ : ℂ) : ℂ :=
  ψ ^ 4 - g ^ 4 - 4 * g ^ 3 * (ψ - g)

/-- Clipped modulus ceiling `p = min(1, A + E)` (`main.tex`, line 2479). -/
def twoDiskP (A E : ℝ) : ℝ :=
  min 1 (A + E)

/-- Primary factorization bound `B₁(A, E) = E^2 (p^2 + 2 p A + 3 A^2)` (`main.tex`, line 2479). -/
def twoDiskB1 (A E : ℝ) : ℝ :=
  let p := twoDiskP A E
  E ^ 2 * (p ^ 2 + 2 * p * A + 3 * A ^ 2)

/-- Integral / unit-disk quadratic bound `B₂(A, E) = v (4 A^2 + 2 - v)`,
`v = min(E^2, 2 A^2 + 1)` (`main.tex`, line 2480). -/
def twoDiskB2 (A E : ℝ) : ℝ :=
  let v := min (E ^ 2) (2 * A ^ 2 + 1)
  v * (4 * A ^ 2 + 2 - v)

/-- Negative collinear remainder profile `F(a, r) = r^2 (6 a^2 - 4 a r + r^2)` (`main.tex`, line 2486). -/
def twoDiskNegColF (a r : ℝ) : ℝ :=
  r ^ 2 * (6 * a ^ 2 - 4 * a * r + r ^ 2)

/-- Positive collinear bound `B_+(A, E) = r_+^2 (6 m^2 + 4 m r_+ + r_+^2)` with
`r_+ = min(E, 1)` and `m = min(A, 1 - r_+)` (`main.tex`, lines 2485, 2487). -/
def twoDiskBPos (A E : ℝ) : ℝ :=
  let rp := min E 1
  let m := min A (1 - rp)
  rp ^ 2 * (6 * m ^ 2 + 4 * m * rp + rp ^ 2)

/-- Negative collinear bound `B_-(A, E) = max{F(A, r_-), F((r_- - 1)_+, r_-)}` with
`r_- = min(E, 1 + A)` (`main.tex`, lines 2485–2488). -/
def twoDiskBNeg (A E : ℝ) : ℝ :=
  let rm := min E (1 + A)
  let astar := max (rm - 1) 0
  max (twoDiskNegColF A rm) (twoDiskNegColF astar rm)

/-- Combined collinear bound `B_col(A, E) = max{B_+, B_-}` (`main.tex`, line 2489). -/
def twoDiskColBound (A E : ℝ) : ℝ :=
  max (twoDiskBPos A E) (twoDiskBNeg A E)

/-- Squared remainder polynomial `Q_A(s) = s^2 (18 A^4 + 12 A^2 + 6 - (12 A^2 + 8) s + 3 s^2)`
on the unit circle `‖ψ‖ = 1` at `‖g‖ = A` (`main.tex`, line 2495). -/
def twoDiskCirclePoly (A s : ℝ) : ℝ :=
  s ^ 2 * (18 * A ^ 4 + 12 * A ^ 2 + 6 - (12 * A ^ 2 + 8) * s + 3 * s ^ 2)

/-- Interior critical point `s_- = (3 A^2 + 2 - A √(4 - 3 A^2)) / 2` of `Q_A` (`main.tex`, line 2503). -/
def twoDiskCircleCrit (A : ℝ) : ℝ :=
  (3 * A ^ 2 + 2 - A * Real.sqrt (4 - 3 * A ^ 2)) / 2

/-- Circle boundary bound `B_circ(A, E)` (`main.tex`, lines 2496–2504):
`0` if `I_A = [(1 - A)^2, min(E^2, (1 + A)^2)]` is empty, and otherwise the square root of the
largest value of `Q_A` at the endpoints of `I_A` and (when `s_- ∈ I_A`) at `s_-`. -/
def twoDiskCircBound (A E : ℝ) : ℝ :=
  let sLo := (1 - A) ^ 2
  let sHi := min (E ^ 2) ((1 + A) ^ 2)
  if sLo ≤ sHi then
    let endMax := max (twoDiskCirclePoly A sLo) (twoDiskCirclePoly A sHi)
    let sm := twoDiskCircleCrit A
    let bestSq :=
      if sLo ≤ sm ∧ sm ≤ sHi then max endMax (twoDiskCirclePoly A sm) else endMax
    Real.sqrt bestSq
  else
    0

/-- Complete boundary-reduced two-disk bound `B₃(A, E) = max{B_col, B_circ}` (`main.tex`, line 2481). -/
def twoDiskB3 (A E : ℝ) : ℝ :=
  max (twoDiskColBound A E) (twoDiskCircBound A E)

/-! ## 2. Factorization Identities, Bound `B₁`, and Complete Response Bounds -/

theorem twoDiskRemainder_eq_mul (g ψ : ℂ) :
    twoDiskRemainder g ψ = (ψ - g) ^ 2 * (ψ ^ 2 + 2 * ψ * g + 3 * g ^ 2) := by
  unfold twoDiskRemainder
  ring

theorem twoDiskRemainder_eq_delta_form (g δ : ℂ) :
    twoDiskRemainder g (g + δ) = δ ^ 2 * (6 * g ^ 2 + 4 * g * δ + δ ^ 2) := by
  unfold twoDiskRemainder
  ring

theorem norm_le_twoDiskP {A E : ℝ} {g ψ : ℂ} (hg : ‖g‖ ≤ A) (hψ : ‖ψ‖ ≤ 1) (hd : ‖ψ - g‖ ≤ E) :
    ‖ψ‖ ≤ twoDiskP A E := by
  unfold twoDiskP
  refine le_min hψ ?_
  calc
    ‖ψ‖ = ‖g + (ψ - g)‖ := by ring_nf
    _ ≤ ‖g‖ + ‖ψ - g‖ := norm_add_le _ _
    _ ≤ A + E := add_le_add hg hd

/-- Pointwise quadratic bound `‖ℛ(g, ψ)‖ ≤ e^2 (p^2 + 2 p A + 3 A^2)` whenever `‖ψ - g‖ ≤ e`,
`‖ψ‖ ≤ p`, and `‖g‖ ≤ A` (used both for `B₁` and for the frozen-`p` convex excess bound). -/
theorem norm_twoDiskRemainder_le_quad {A p e : ℝ} (_hA : 0 ≤ A) (hp : 0 ≤ p) (_he : 0 ≤ e)
    {g ψ : ℂ} (hg : ‖g‖ ≤ A) (hψp : ‖ψ‖ ≤ p) (hd : ‖ψ - g‖ ≤ e) :
    ‖twoDiskRemainder g ψ‖ ≤ e ^ 2 * (p ^ 2 + 2 * p * A + 3 * A ^ 2) := by
  rw [twoDiskRemainder_eq_mul, norm_mul, norm_pow]
  have hd2 : ‖ψ - g‖ ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hfac : ‖ψ ^ 2 + 2 * ψ * g + 3 * g ^ 2‖ ≤ p ^ 2 + 2 * p * A + 3 * A ^ 2 := by
    have h1 : ‖ψ ^ 2 + 2 * ψ * g + 3 * g ^ 2‖ ≤ ‖ψ ^ 2‖ + ‖2 * ψ * g‖ + ‖3 * g ^ 2‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    simp only [norm_pow, norm_mul, Complex.norm_ofNat] at h1
    have hp2 : ‖ψ‖ ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hψp 2
    have hg2 : ‖g‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
    have hpg : ‖ψ‖ * ‖g‖ ≤ p * A := mul_le_mul hψp hg (norm_nonneg _) hp
    linarith
  exact mul_le_mul hd2 hfac (norm_nonneg _) (sq_nonneg e)

/-- **Lemma `j:finite:disk-response`, Bound `B₁` (`main.tex`, line 2479).** -/
theorem norm_twoDiskRemainder_le_B1 {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    {g ψ : ℂ} (hg : ‖g‖ ≤ A) (hψ : ‖ψ‖ ≤ 1) (hd : ‖ψ - g‖ ≤ E) :
    ‖twoDiskRemainder g ψ‖ ≤ twoDiskB1 A E := by
  have hp_le := norm_le_twoDiskP hg hψ hd
  have hp_nn : 0 ≤ twoDiskP A E := (norm_nonneg ψ).trans hp_le
  exact norm_twoDiskRemainder_le_quad hA hp_nn hE hg hp_le hd

/-- Pointwise fourth-power difference bound `‖ψ^4 - g^4‖ ≤ e (p^3 + p^2 A + p A^2 + A^3)`
(`main.tex`, lines 2507, 2604). -/
theorem norm_pow_four_sub_le_factor {A p e : ℝ} (_hA : 0 ≤ A) (hp : 0 ≤ p) (he : 0 ≤ e)
    {g ψ : ℂ} (hg : ‖g‖ ≤ A) (hψp : ‖ψ‖ ≤ p) (hd : ‖ψ - g‖ ≤ e) :
    ‖ψ ^ 4 - g ^ 4‖ ≤ e * (p ^ 3 + p ^ 2 * A + p * A ^ 2 + A ^ 3) := by
  have hfac_eq : ψ ^ 4 - g ^ 4 = (ψ - g) * (ψ ^ 3 + ψ ^ 2 * g + ψ * g ^ 2 + g ^ 3) := by ring
  rw [hfac_eq, norm_mul]
  have hsum :
      ‖ψ ^ 3 + ψ ^ 2 * g + ψ * g ^ 2 + g ^ 3‖ ≤ p ^ 3 + p ^ 2 * A + p * A ^ 2 + A ^ 3 := by
    have h1 : ‖ψ ^ 3 + ψ ^ 2 * g + ψ * g ^ 2 + g ^ 3‖ ≤
        ‖ψ ^ 3‖ + ‖ψ ^ 2 * g‖ + ‖ψ * g ^ 2‖ + ‖g ^ 3‖ := by
      have ha := norm_add_le (ψ ^ 3 + ψ ^ 2 * g + ψ * g ^ 2) (g ^ 3)
      have hb := norm_add_le (ψ ^ 3 + ψ ^ 2 * g) (ψ * g ^ 2)
      have hc := norm_add_le (ψ ^ 3) (ψ ^ 2 * g)
      linarith
    simp only [norm_pow, norm_mul] at h1
    have hp3 : ‖ψ‖ ^ 3 ≤ p ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hψp 3
    have hg3 : ‖g‖ ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hg 3
    have hp2g : ‖ψ‖ ^ 2 * ‖g‖ ≤ p ^ 2 * A :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hψp 2) hg (norm_nonneg _) (sq_nonneg p)
    have hpg2 : ‖ψ‖ * ‖g‖ ^ 2 ≤ p * A ^ 2 :=
      mul_le_mul hψp (pow_le_pow_left₀ (norm_nonneg _) hg 2) (sq_nonneg _) hp
    linarith
  exact mul_le_mul hd hsum (norm_nonneg _) he

/-- **Lemma `j:finite:disk-response`, complete fourth-power response bound (`main.tex`, line 2507).** -/
theorem norm_pow_four_sub_le_twoDisk {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    {g ψ : ℂ} (hg : ‖g‖ ≤ A) (hψ : ‖ψ‖ ≤ 1) (hd : ‖ψ - g‖ ≤ E) :
    ‖ψ ^ 4 - g ^ 4‖ ≤
      E * (twoDiskP A E ^ 3 + twoDiskP A E ^ 2 * A + twoDiskP A E * A ^ 2 + A ^ 3) := by
  have hp_le := norm_le_twoDiskP hg hψ hd
  exact norm_pow_four_sub_le_factor hA ((norm_nonneg ψ).trans hp_le) hE hg hp_le hd

/-- Constant triangle bound `‖ψ^4 - g^4‖ ≤ p^4 + A^4` (`main.tex`, line 2606). -/
theorem norm_pow_four_sub_le_const {A p : ℝ} (_hA : 0 ≤ A) (_hp : 0 ≤ p)
    {g ψ : ℂ} (hg : ‖g‖ ≤ A) (hψp : ‖ψ‖ ≤ p) :
    ‖ψ ^ 4 - g ^ 4‖ ≤ p ^ 4 + A ^ 4 := by
  calc
    ‖ψ ^ 4 - g ^ 4‖ ≤ ‖ψ ^ 4‖ + ‖g ^ 4‖ := norm_sub_le _ _
    _ = ‖ψ‖ ^ 4 + ‖g‖ ^ 4 := by simp [norm_pow]
    _ ≤ p ^ 4 + A ^ 4 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) hψp 4) (pow_le_pow_left₀ (norm_nonneg _) hg 4)

/-! ## 3. Rotation-Free Norm-Square Identities and Bound `B₂` -/

private theorem norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Rotation-free exact polynomial identity for `‖6 g^2 + 4 g δ + δ^2‖^2` (`main.tex`, line 2530). -/
private theorem norm_sq_six_four_one_eq (g δ : ℂ) :
    let a2 := ‖g‖ ^ 2
    let s := ‖δ‖ ^ 2
    let u := g.re * δ.re + g.im * δ.im
    ‖6 * g ^ 2 + 4 * g * δ + δ ^ 2‖ ^ 2 =
      36 * a2 ^ 2 + 4 * a2 * s + s ^ 2 + 8 * u * (6 * a2 + s) + 24 * u ^ 2 := by
  dsimp only
  rw [norm_sq_eq_re_sq_add_im_sq, norm_sq_eq_re_sq_add_im_sq, norm_sq_eq_re_sq_add_im_sq]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, sq,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- Exact sum-of-squares identity `(4 ‖g‖^2 + 2 ‖g + δ‖^2 - ‖δ‖^2)^2 = ‖6 g^2 + 4 g δ + δ^2‖^2 + 8 (g_r δ_i - g_i δ_r)^2`. -/
private theorem norm_sq_six_four_one_sos (g δ : ℂ) :
    (4 * ‖g‖ ^ 2 + 2 * ‖g + δ‖ ^ 2 - ‖δ‖ ^ 2) ^ 2 =
      ‖6 * g ^ 2 + 4 * g * δ + δ ^ 2‖ ^ 2 + 8 * (g.re * δ.im - g.im * δ.re) ^ 2 := by
  rw [norm_sq_eq_re_sq_add_im_sq g, norm_sq_eq_re_sq_add_im_sq (g + δ),
    norm_sq_eq_re_sq_add_im_sq δ, norm_sq_eq_re_sq_add_im_sq]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, sq,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- **Lemma `j:finite:disk-response`, Bound `B₂` (`main.tex`, line 2480).** -/
theorem norm_twoDiskRemainder_le_B2 {A E : ℝ} (_hA : 0 ≤ A) (_hE : 0 ≤ E)
    {g ψ : ℂ} (hg : ‖g‖ ≤ A) (hψ : ‖ψ‖ ≤ 1) (hd : ‖ψ - g‖ ≤ E) :
    ‖twoDiskRemainder g ψ‖ ≤ twoDiskB2 A E := by
  let δ : ℂ := ψ - g
  have hψ_eq : ψ = g + δ := by dsimp [δ]; ring
  have hs_le : ‖δ‖ ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have ha2_le : ‖g‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
  have hP_le : ‖g + δ‖ ^ 2 ≤ 1 := by
    rw [← hψ_eq]
    nlinarith [norm_nonneg ψ]
  -- Show `0 ≤ 4 ‖g‖^2 + 2 ‖g + δ‖^2 - ‖δ‖^2` by `‖δ‖^2 ≤ 2 ‖g + δ‖^2 + 2 ‖g‖^2`.
  have hnonneg_cap : 0 ≤ 4 * ‖g‖ ^ 2 + 2 * ‖g + δ‖ ^ 2 - ‖δ‖ ^ 2 := by
    rw [norm_sq_eq_re_sq_add_im_sq g, norm_sq_eq_re_sq_add_im_sq (g + δ),
      norm_sq_eq_re_sq_add_im_sq δ]
    simp only [Complex.add_re, Complex.add_im]
    have h1 : 0 ≤ (2 * g.re + δ.re) ^ 2 + (2 * g.im + δ.im) ^ 2 + 2 * (g.re ^ 2 + g.im ^ 2) := by
      positivity
    linarith
  have hW_le : ‖6 * g ^ 2 + 4 * g * δ + δ ^ 2‖ ≤ 4 * A ^ 2 + 2 - ‖δ‖ ^ 2 := by
    have hsos := norm_sq_six_four_one_sos g δ
    have hsq_le : ‖6 * g ^ 2 + 4 * g * δ + δ ^ 2‖ ^ 2 ≤
        (4 * ‖g‖ ^ 2 + 2 * ‖g + δ‖ ^ 2 - ‖δ‖ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (g.re * δ.im - g.im * δ.re)]
    have h1 : ‖6 * g ^ 2 + 4 * g * δ + δ ^ 2‖ ≤ 4 * ‖g‖ ^ 2 + 2 * ‖g + δ‖ ^ 2 - ‖δ‖ ^ 2 := by
      nlinarith [norm_nonneg (6 * g ^ 2 + 4 * g * δ + δ ^ 2)]
    linarith
  have hR_le_s : ‖twoDiskRemainder g ψ‖ ≤ ‖δ‖ ^ 2 * (4 * A ^ 2 + 2 - ‖δ‖ ^ 2) := by
    rw [hψ_eq, twoDiskRemainder_eq_delta_form, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left hW_le (sq_nonneg ‖δ‖)
  -- Maximize `s * (4 A^2 + 2 - s)` on `0 ≤ s ≤ E^2` at `v = min (E^2) (2 A^2 + 1)`.
  unfold twoDiskB2
  set s := ‖δ‖ ^ 2
  set v := min (E ^ 2) (2 * A ^ 2 + 1)
  have hs_nn : 0 ≤ s := sq_nonneg _
  have hstep : s * (4 * A ^ 2 + 2 - s) ≤ v * (4 * A ^ 2 + 2 - v) := by
    rcases le_or_gt (E ^ 2) (2 * A ^ 2 + 1) with hE2 | hE2
    · have hv : v = E ^ 2 := min_eq_left hE2
      rw [hv]
      have hdiff : E ^ 2 * (4 * A ^ 2 + 2 - E ^ 2) - s * (4 * A ^ 2 + 2 - s) =
          (E ^ 2 - s) * (4 * A ^ 2 + 2 - E ^ 2 - s) := by ring
      have hpos1 : 0 ≤ E ^ 2 - s := by linarith
      have hpos2 : 0 ≤ 4 * A ^ 2 + 2 - E ^ 2 - s := by linarith
      nlinarith
    · have hv : v = 2 * A ^ 2 + 1 := min_eq_right hE2.le
      rw [hv]
      have hdiff : (2 * A ^ 2 + 1) * (4 * A ^ 2 + 2 - (2 * A ^ 2 + 1)) -
          s * (4 * A ^ 2 + 2 - s) = (2 * A ^ 2 + 1 - s) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * A ^ 2 + 1 - s)]
  exact hR_le_s.trans hstep

/-! ## 4. Collinear & Circle Boundary Reduction (`B₃ = max{B_col, B_circ}`) -/

private theorem quad_le_max_endpoints {c b a u uLo uHi : ℝ} (hc : 0 ≤ c)
    (hlo : uLo ≤ u) (hhi : u ≤ uHi) :
    a + b * u + c * u ^ 2 ≤ max (a + b * uLo + c * uLo ^ 2) (a + b * uHi + c * uHi ^ 2) := by
  by_cases hlen : uLo = uHi
  · have hu : u = uLo := by linarith
    subst hu hlen
    exact le_max_left _ _
  · have hlt : uLo < uHi := lt_of_le_of_ne (hlo.trans hhi) hlen
    have hpos : 0 < uHi - uLo := sub_pos.mpr hlt
    let θ := (u - uLo) / (uHi - uLo)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hpos.le
    have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hu_eq : u = (1 - θ) * uLo + θ * uHi := by
      dsimp [θ]
      field_simp [hpos.ne']
      ring
    have hid :
        a + b * ((1 - θ) * uLo + θ * uHi) + c * ((1 - θ) * uLo + θ * uHi) ^ 2 =
          (1 - θ) * (a + b * uLo + c * uLo ^ 2) + θ * (a + b * uHi + c * uHi ^ 2) -
            c * θ * (1 - θ) * (uHi - uLo) ^ 2 := by ring
    have hnonneg : 0 ≤ c * θ * (1 - θ) * (uHi - uLo) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hc hθ0) (by linarith)) (sq_nonneg _)
    set M := max (a + b * uLo + c * uLo ^ 2) (a + b * uHi + c * uHi ^ 2)
    have h1 : (1 - θ) * (a + b * uLo + c * uLo ^ 2) ≤ (1 - θ) * M :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
    have h2 : θ * (a + b * uHi + c * uHi ^ 2) ≤ θ * M :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0
    rw [hu_eq, hid]
    linarith

/-- Positive collinear branch monotonicity (`main.tex`, lines 2537–2540):
for `0 ≤ A`, `0 ≤ E`, `0 ≤ a ≤ A`, `0 ≤ r ≤ E`, and `a + r ≤ 1`,
`r^2 (6 a^2 + 4 a r + r^2) ≤ twoDiskBPos A E`. -/
private theorem pos_collinear_le_twoDiskBPos {A E a r : ℝ}
    (hA : 0 ≤ A) (ha0 : 0 ≤ a) (haA : a ≤ A) (hr0 : 0 ≤ r) (hrE : r ≤ E) (har1 : a + r ≤ 1) :
    r ^ 2 * (6 * a ^ 2 + 4 * a * r + r ^ 2) ≤ twoDiskBPos A E := by
  unfold twoDiskBPos
  set rp := min E 1
  have hr_le_rp : r ≤ rp := le_min hrE (by linarith)
  have hrp_le_one : rp ≤ 1 := min_le_right E 1
  have hrp0 : 0 ≤ rp := hr0.trans hr_le_rp
  set ma := min A (1 - r)
  have ha_le_ma : a ≤ ma := le_min haA (by linarith)
  have hma0 : 0 ≤ ma := ha0.trans ha_le_ma
  have hstep1 :
      r ^ 2 * (6 * a ^ 2 + 4 * a * r + r ^ 2) ≤ r ^ 2 * (6 * ma ^ 2 + 4 * ma * r + r ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
    have ha2 : a ^ 2 ≤ ma ^ 2 := pow_le_pow_left₀ ha0 ha_le_ma 2
    nlinarith
  -- Show `t ↦ t^2 * (6 * (min A (1 - t))^2 + 4 * (min A (1 - t)) * t + t^2)` is nondecreasing on `[0, 1]`.
  let f (t : ℝ) : ℝ :=
    let mt := min A (1 - t)
    t ^ 2 * (6 * mt ^ 2 + 4 * mt * t + t ^ 2)
  have hf_branchA {t1 t2 : ℝ} (ht1 : 0 ≤ t1) (h12 : t1 ≤ t2) (ht2A : A ≤ 1 - t2) :
      f t1 ≤ f t2 := by
    have ht1A : A ≤ 1 - t1 := by linarith
    dsimp [f]
    rw [min_eq_left ht1A, min_eq_left ht2A]
    have ht2 : 0 ≤ t2 := ht1.trans h12
    have hsq : t1 ^ 2 ≤ t2 ^ 2 := pow_le_pow_left₀ ht1 h12 2
    have hfac : 6 * A ^ 2 + 4 * A * t1 + t1 ^ 2 ≤ 6 * A ^ 2 + 4 * A * t2 + t2 ^ 2 := by
      nlinarith
    exact mul_le_mul hsq hfac (by positivity) (by positivity)
  have hf_branch1 {t1 t2 : ℝ} (ht1 : 0 ≤ t1) (h12 : t1 ≤ t2) (ht1A : 1 - t1 ≤ A) :
      f t1 ≤ f t2 := by
    have ht2A : 1 - t2 ≤ A := by linarith
    dsimp [f]
    rw [min_eq_right ht1A, min_eq_right ht2A]
    let g (t : ℝ) : ℝ := 6 * t ^ 2 - 8 * t ^ 3 + 3 * t ^ 4
    have hgd : ∀ t : ℝ, HasDerivAt g (12 * t * (1 - t) ^ 2) t := by
      intro t
      have h2 := (hasDerivAt_pow 2 t).const_mul (6 : ℝ)
      have h3 := (hasDerivAt_pow 3 t).const_mul (8 : ℝ)
      have h4 := (hasDerivAt_pow 4 t).const_mul (3 : ℝ)
      exact ((h2.sub h3).add h4).congr_deriv (by ring)
    have hmono : MonotoneOn g (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (hgd t).continuousAt.continuousWithinAt)
        (fun t _ => (hgd t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [interior_Ici] at ht
      rw [(hgd t).deriv]
      have ht_nn : 0 ≤ t := le_of_lt ht
      positivity
    have hg_le := hmono ht1 (ht1.trans h12) h12
    have he1 : t1 ^ 2 * (6 * (1 - t1) ^ 2 + 4 * (1 - t1) * t1 + t1 ^ 2) = g t1 := by
      dsimp [g]; ring
    have he2 : t2 ^ 2 * (6 * (1 - t2) ^ 2 + 4 * (1 - t2) * t2 + t2 ^ 2) = g t2 := by
      dsimp [g]; ring
    linarith
  have hstep2 : f r ≤ f rp := by
    rcases le_total A (1 - rp) with h1 | h1
    · exact hf_branchA hr0 hr_le_rp h1
    · rcases le_total (1 - r) A with h2 | h2
      · exact hf_branch1 hr0 hr_le_rp h2
      · -- Split at `t0 = 1 - A ∈ [r, rp]`!
        have ht0_ge_r : r ≤ 1 - A := by linarith
        have ht0_le_rp : 1 - A ≤ rp := by linarith
        have ht0_nn : 0 ≤ 1 - A := hr0.trans ht0_ge_r
        have hleft : f r ≤ f (1 - A) := hf_branchA hr0 ht0_ge_r (by linarith)
        have hright : f (1 - A) ≤ f rp := hf_branch1 ht0_nn ht0_le_rp (by linarith)
        exact hleft.trans hright
  exact hstep1.trans hstep2

/-- Negative collinear branch monotonicity (`main.tex`, lines 2541–2552):
for `0 ≤ A`, `0 ≤ E`, `max(r - 1, 0) ≤ a ≤ A`, and `0 ≤ r ≤ min(E, 1 + A)`,
`twoDiskNegColF a r ≤ twoDiskBNeg A E`. -/
private theorem neg_collinear_le_twoDiskBNeg {A E a r : ℝ}
    (_hA : 0 ≤ A) (ha_lo : max (r - 1) 0 ≤ a) (haA : a ≤ A)
    (hr0 : 0 ≤ r) (hr_rm : r ≤ min E (1 + A)) :
    twoDiskNegColF a r ≤ twoDiskBNeg A E := by
  unfold twoDiskBNeg
  set rm := min E (1 + A)
  -- Step 1: Convexity of `a ↦ twoDiskNegColF a r` on `[max(r - 1, 0), A]`.
  have hconv_a :
      twoDiskNegColF a r ≤ max (twoDiskNegColF (max (r - 1) 0) r) (twoDiskNegColF A r) := by
    have heq : ∀ x : ℝ, twoDiskNegColF x r = r ^ 4 + (-4 * r ^ 3) * x + (6 * r ^ 2) * x ^ 2 := by
      intro x; unfold twoDiskNegColF; ring
    rw [heq a, heq (max (r - 1) 0), heq A]
    exact quad_le_max_endpoints (by positivity) ha_lo haA
  -- Step 2: `t ↦ twoDiskNegColF A t` is nondecreasing on `[0, ∞)` since `F_r(A, t) = 4 t ((t - 3A/2)^2 + 3A^2/4) ≥ 0`.
  have hmono_A : twoDiskNegColF A r ≤ twoDiskNegColF A rm := by
    let gA (t : ℝ) : ℝ := 6 * A ^ 2 * t ^ 2 - 4 * A * t ^ 3 + t ^ 4
    have hgA_deriv : ∀ t : ℝ, HasDerivAt gA (4 * t * ((t - 3 * A / 2) ^ 2 + 3 * A ^ 2 / 4)) t := by
      intro t
      have h2 := (hasDerivAt_pow 2 t).const_mul (6 * A ^ 2)
      have h3 := (hasDerivAt_pow 3 t).const_mul (4 * A)
      have h4 := hasDerivAt_pow 4 t
      exact ((h2.sub h3).add h4).congr_deriv (by ring)
    have hmono : MonotoneOn gA (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hgA_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hgA_deriv t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [interior_Ici] at ht
      rw [(hgA_deriv t).deriv]
      have ht_nn : 0 ≤ t := le_of_lt ht
      positivity
    have hle := hmono hr0 (hr0.trans hr_rm) hr_rm
    have he1 : twoDiskNegColF A r = gA r := by unfold twoDiskNegColF; dsimp [gA]; ring
    have he2 : twoDiskNegColF A rm = gA rm := by unfold twoDiskNegColF; dsimp [gA]; ring
    linarith
  -- Step 3: `t ↦ twoDiskNegColF (max (t - 1) 0) t` is nondecreasing on `[0, ∞)` (`t^4` on `[0, 1]`,
  -- `t^2 (3 t^2 - 8 t + 6)` with derivative `12 t (t - 1)^2 ≥ 0` on `[1, ∞)`).
  have hmono_low : twoDiskNegColF (max (r - 1) 0) r ≤ twoDiskNegColF (max (rm - 1) 0) rm := by
    let g2 (t : ℝ) : ℝ := 3 * t ^ 4 - 8 * t ^ 3 + 6 * t ^ 2
    have hg2_deriv : ∀ t : ℝ, HasDerivAt g2 (12 * t * (t - 1) ^ 2) t := by
      intro t
      have h4 := (hasDerivAt_pow 4 t).const_mul (3 : ℝ)
      have h3 := (hasDerivAt_pow 3 t).const_mul (8 : ℝ)
      have h2 := (hasDerivAt_pow 2 t).const_mul (6 : ℝ)
      exact ((h4.sub h3).add h2).congr_deriv (by ring)
    have hg2_mono : MonotoneOn g2 (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hg2_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hg2_deriv t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [interior_Ici] at ht
      rw [(hg2_deriv t).deriv]
      have ht_nn : 0 ≤ t := le_of_lt ht
      positivity
    have heval_le1 : ∀ {t : ℝ}, t ≤ 1 → twoDiskNegColF (max (t - 1) 0) t = t ^ 4 := by
      intro t ht
      unfold twoDiskNegColF
      rw [max_eq_right (by linarith)]
      ring
    have heval_ge1 : ∀ {t : ℝ}, 1 ≤ t → twoDiskNegColF (max (t - 1) 0) t = g2 t := by
      intro t ht
      unfold twoDiskNegColF
      rw [max_eq_left (by linarith)]
      dsimp [g2]; ring
    rcases le_total rm 1 with hrm1 | hrm1
    · rw [heval_le1 (hr_rm.trans hrm1), heval_le1 hrm1]
      exact pow_le_pow_left₀ hr0 hr_rm 4
    · rcases le_total 1 r with hr1 | hr1
      · rw [heval_ge1 hr1, heval_ge1 hrm1]
        exact hg2_mono hr0 (hr0.trans hr_rm) hr_rm
      · have h1 : twoDiskNegColF (max (r - 1) 0) r ≤ 1 := by
          rw [heval_le1 hr1]
          calc
            r ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ hr0 hr1 4
            _ = 1 := by norm_num
        have h2 : (1 : ℝ) = g2 1 := by dsimp [g2]; norm_num
        have h3 : g2 1 ≤ twoDiskNegColF (max (rm - 1) 0) rm := by
          rw [heval_ge1 hrm1]
          exact hg2_mono (by norm_num) (hr0.trans hr_rm) hrm1
        linarith
  calc
    twoDiskNegColF a r
        ≤ max (twoDiskNegColF (max (r - 1) 0) r) (twoDiskNegColF A r) := hconv_a
    _ ≤ max (twoDiskNegColF A rm) (twoDiskNegColF (max (rm - 1) 0) rm) := by
        rw [max_comm]
        exact max_le_max hmono_A hmono_low

private theorem twoDiskCirclePoly_nonneg (A s : ℝ) : 0 ≤ twoDiskCirclePoly A s := by
  unfold twoDiskCirclePoly
  have hpos : 0 ≤ 18 * A ^ 4 + 12 * A ^ 2 + 6 - (12 * A ^ 2 + 8) * s + 3 * s ^ 2 := by
    have hid :
        18 * A ^ 4 + 12 * A ^ 2 + 6 - (12 * A ^ 2 + 8) * s + 3 * s ^ 2 =
          3 * (s - (2 * A ^ 2 + 4 / 3)) ^ 2 + (2 / 3) * (3 * A ^ 2 - 1) ^ 2 := by ring
    rw [hid]
    positivity
  exact mul_nonneg (sq_nonneg s) hpos

/-- Exact critical-point maximization of `Q_A(s)` on `I_A = [(1 - A)^2, min(E^2, (1 + A)^2)]`
(`main.tex`, lines 2495–2504, 2557–2562). -/
private theorem twoDiskCirclePoly_le_circBound_sq {A E s : ℝ}
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    (hs_lo : (1 - A) ^ 2 ≤ s) (hs_hi : s ≤ min (E ^ 2) ((1 + A) ^ 2)) :
    twoDiskCirclePoly A s ≤ twoDiskCircBound A E ^ 2 := by
  unfold twoDiskCircBound
  set sLo := (1 - A) ^ 2
  set sHi := min (E ^ 2) ((1 + A) ^ 2)
  have hLoHi : sLo ≤ sHi := hs_lo.trans hs_hi
  simp only [hLoHi, ↓reduceIte]
  set endMax := max (twoDiskCirclePoly A sLo) (twoDiskCirclePoly A sHi)
  set sm := twoDiskCircleCrit A
  set bestSq :=
    if sLo ≤ sm ∧ sm ≤ sHi then max endMax (twoDiskCirclePoly A sm) else endMax
  have hbest_nn : 0 ≤ bestSq := by
    have he_nn : 0 ≤ endMax := (twoDiskCirclePoly_nonneg A sLo).trans (le_max_left _ _)
    dsimp [bestSq]
    split_ifs
    · exact he_nn.trans (le_max_left _ _)
    · exact he_nn
  rw [Real.sq_sqrt hbest_nn]
  -- Derivative factorization `Q_A'(t) = 12 * t * (t - sm) * (t - sp)`.
  have hrad_nn : 0 ≤ 4 - 3 * A ^ 2 := by nlinarith
  let D := Real.sqrt (4 - 3 * A ^ 2)
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = 4 - 3 * A ^ 2 := Real.sq_sqrt hrad_nn
  let sp := (3 * A ^ 2 + 2 + A * D) / 2
  have hsm_le_sp : sm ≤ sp := by
    change (3 * A ^ 2 + 2 - A * D) / 2 ≤ (3 * A ^ 2 + 2 + A * D) / 2
    nlinarith [mul_nonneg hA0 hD_nn]
  have hsm_nn : 0 ≤ sm := by
    change 0 ≤ (3 * A ^ 2 + 2 - A * D) / 2
    have hprod_sq : (A * D) ^ 2 ≤ (3 * A ^ 2 + 2) ^ 2 := by
      have hid : (3 * A ^ 2 + 2) ^ 2 - A ^ 2 * (4 - 3 * A ^ 2) = 12 * A ^ 4 + 8 * A ^ 2 + 4 := by ring
      rw [mul_pow, hD_sq]
      linarith [sq_nonneg (A ^ 2), sq_nonneg A]
    nlinarith [mul_nonneg hA0 hD_nn]
  have hderiv : ∀ t : ℝ, HasDerivAt (twoDiskCirclePoly A) (12 * t * (t - sm) * (t - sp)) t := by
    intro t
    have heq_fn : twoDiskCirclePoly A =
        fun x : ℝ => (18 * A ^ 4 + 12 * A ^ 2 + 6) * x ^ 2 -
          (12 * A ^ 2 + 8) * x ^ 3 + 3 * x ^ 4 := by
      funext x; unfold twoDiskCirclePoly; ring
    rw [heq_fn]
    have h2 := (hasDerivAt_pow 2 t).const_mul (18 * A ^ 4 + 12 * A ^ 2 + 6)
    have h3 := (hasDerivAt_pow 3 t).const_mul (12 * A ^ 2 + 8)
    have h4 := (hasDerivAt_pow 4 t).const_mul (3 : ℝ)
    refine ((h2.sub h3).add h4).congr_deriv ?_
    have hvieta_sum : sm + sp = 3 * A ^ 2 + 2 := by
      change (3 * A ^ 2 + 2 - A * D) / 2 + (3 * A ^ 2 + 2 + A * D) / 2 = 3 * A ^ 2 + 2
      ring
    have hvieta_prod : sm * sp = 3 * A ^ 4 + 2 * A ^ 2 + 1 := by
      change ((3 * A ^ 2 + 2 - A * D) / 2) * ((3 * A ^ 2 + 2 + A * D) / 2) =
        3 * A ^ 4 + 2 * A ^ 2 + 1
      have h1 : ((3 * A ^ 2 + 2 - A * D) / 2) * ((3 * A ^ 2 + 2 + A * D) / 2) =
          ((3 * A ^ 2 + 2) ^ 2 - A ^ 2 * D ^ 2) / 4 := by ring
      rw [h1, hD_sq]
      ring
    calc
      (18 * A ^ 4 + 12 * A ^ 2 + 6) * (2 * t ^ (2 - 1)) -
          (12 * A ^ 2 + 8) * (3 * t ^ (3 - 1)) + 3 * (4 * t ^ (4 - 1))
        = 12 * t * (t ^ 2 - (3 * A ^ 2 + 2) * t + (3 * A ^ 4 + 2 * A ^ 2 + 1)) := by ring
      _ = 12 * t * (t ^ 2 - (sm + sp) * t + sm * sp) := by rw [hvieta_sum, hvieta_prod]
      _ = 12 * t * (t - sm) * (t - sp) := by ring
  -- Monotonicity on `[0, sm]`, antitonicity on `[sm, sp]`, monotonicity on `[sp, ∞)`.
  have hmono_left : MonotoneOn (twoDiskCirclePoly A) (Icc 0 sm) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 sm)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t).deriv]
    have ht0 : 0 ≤ t := ht.1.le
    have htsm : t - sm ≤ 0 := by linarith [ht.2]
    have htsp : t - sp ≤ 0 := by linarith [ht.2, hsm_le_sp]
    have hprod_nn : 0 ≤ (t - sm) * (t - sp) := mul_nonneg_of_nonpos_of_nonpos htsm htsp
    nlinarith
  have hanti_mid : AntitoneOn (twoDiskCirclePoly A) (Icc sm sp) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc sm sp)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t).deriv]
    have ht0 : 0 ≤ t := hsm_nn.trans ht.1.le
    have htsm : 0 ≤ t - sm := by linarith [ht.1]
    have htsp : t - sp ≤ 0 := by linarith [ht.2]
    have hprod_np : (t - sm) * (t - sp) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htsm htsp
    nlinarith
  have hmono_right : MonotoneOn (twoDiskCirclePoly A) (Ici sp) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici sp)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    have ht_gt : sp < t := ht
    rw [(hderiv t).deriv]
    have ht0 : 0 ≤ t := (hsm_nn.trans hsm_le_sp).trans ht_gt.le
    have htsm : 0 ≤ t - sm := by linarith
    have htsp : 0 ≤ t - sp := by linarith
    positivity
  have hs0 : 0 ≤ s := (sq_nonneg (1 - A)).trans hs_lo
  have hend_le_best : endMax ≤ bestSq := by
    dsimp [bestSq]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  rcases le_or_gt s sm with h1 | h1
  · rcases le_or_gt sHi sm with hHi_sm | hHi_sm
    · have hle : twoDiskCirclePoly A s ≤ twoDiskCirclePoly A sHi :=
        hmono_left ⟨hs0, h1⟩ ⟨hs0.trans hs_hi, hHi_sm⟩ hs_hi
      exact hle.trans ((le_max_right _ _).trans hend_le_best)
    · have hmem : sLo ≤ sm ∧ sm ≤ sHi := ⟨hs_lo.trans h1, hHi_sm.le⟩
      have hle : twoDiskCirclePoly A s ≤ twoDiskCirclePoly A sm :=
        hmono_left ⟨hs0, h1⟩ ⟨hsm_nn, le_rfl⟩ h1
      dsimp [bestSq]
      simp only [hmem]
      exact hle.trans (le_max_right _ _)
  · rcases le_or_gt s sp with h2 | h2
    · rcases le_or_gt sm sLo with hLo_sm | hLo_sm
      · have hle : twoDiskCirclePoly A s ≤ twoDiskCirclePoly A sLo :=
          hanti_mid ⟨hLo_sm, hs_lo.trans h2⟩ ⟨h1.le, h2⟩ hs_lo
        exact hle.trans ((le_max_left _ _).trans hend_le_best)
      · have hmem : sLo ≤ sm ∧ sm ≤ sHi := ⟨hLo_sm.le, h1.le.trans hs_hi⟩
        have hle : twoDiskCirclePoly A s ≤ twoDiskCirclePoly A sm :=
          hanti_mid ⟨le_rfl, hsm_le_sp⟩ ⟨h1.le, h2⟩ h1.le
        dsimp [bestSq]
        simp only [hmem]
        exact hle.trans (le_max_right _ _)
    · have hle : twoDiskCirclePoly A s ≤ twoDiskCirclePoly A sHi :=
        hmono_right h2.le (h2.le.trans hs_hi) hs_hi
      exact hle.trans ((le_max_right _ _).trans hend_le_best)

private theorem twoDiskBPos_le_B3 (A E : ℝ) : twoDiskBPos A E ≤ twoDiskB3 A E :=
  (le_max_left _ _).trans (le_max_left _ _)

private theorem twoDiskBNeg_le_B3 (A E : ℝ) : twoDiskBNeg A E ≤ twoDiskB3 A E :=
  (le_max_right _ _).trans (le_max_left _ _)

private theorem twoDiskCircBound_le_B3 (A E : ℝ) : twoDiskCircBound A E ≤ twoDiskB3 A E :=
  le_max_right _ _

private theorem twoDiskCircBound_nonneg (A E : ℝ) : 0 ≤ twoDiskCircBound A E := by
  dsimp only [twoDiskCircBound]
  by_cases h : (1 - A) ^ 2 ≤ min (E ^ 2) ((1 + A) ^ 2)
  · simp only [h, ↓reduceIte]
    exact Real.sqrt_nonneg _
  · simp only [h, ↓reduceIte]
    exact le_refl (0 : ℝ)

private theorem twoDiskNegColF_nonneg (a r : ℝ) : 0 ≤ twoDiskNegColF a r := by
  unfold twoDiskNegColF
  have hid : 6 * a ^ 2 - 4 * a * r + r ^ 2 = 2 * a ^ 2 + (2 * a - r) ^ 2 := by ring
  rw [hid]
  positivity

private theorem twoDiskB3_nonneg (A E : ℝ) : 0 ≤ twoDiskB3 A E :=
  (twoDiskNegColF_nonneg A (min E (1 + A))).trans
    ((le_max_left _ _).trans (twoDiskBNeg_le_B3 A E))

private def twoDiskH (a s x : ℝ) : ℝ :=
  36 * a ^ 4 + 4 * a ^ 2 * s + s ^ 2 + 8 * x * (6 * a ^ 2 + s) + 24 * x ^ 2

private def twoDiskCircleM (s t : ℝ) : ℝ :=
  (6 - 8 * s + 3 * s ^ 2) + (12 - 12 * s) * t + 18 * t ^ 2

private theorem circle_branch_le_B3_sq {A E a r : ℝ}
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (ha0 : 0 ≤ a) (haA : a ≤ A)
    (hr0 : 0 ≤ r) (hrE : r ≤ E) (ha_ge : r - 1 ≤ a) (har1 : 1 < a + r) :
    (r ^ 2) ^ 2 * twoDiskH a (r ^ 2) ((1 - a ^ 2 - r ^ 2) / 2) ≤ twoDiskB3 A E ^ 2 := by
  have hr_rm : r ≤ min E (1 + A) := le_min hrE (by linarith)
  have h1r_le_a : 1 - r ≤ a := by linarith
  have habs_1r_a : |1 - r| ≤ a := abs_le.mpr ⟨by linarith, h1r_le_a⟩
  have h1mr_sq : (1 - r) ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs (1 - r)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_1r_a 2
  have ha2_le_A2 : a ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ ha0 haA 2
  have hH_eq : twoDiskH a (r ^ 2) ((1 - a ^ 2 - r ^ 2) / 2) = twoDiskCircleM (r ^ 2) (a ^ 2) := by
    unfold twoDiskH twoDiskCircleM
    ring
  have hM_le : twoDiskCircleM (r ^ 2) (a ^ 2) ≤
      max (twoDiskCircleM (r ^ 2) ((1 - r) ^ 2)) (twoDiskCircleM (r ^ 2) (A ^ 2)) := by
    unfold twoDiskCircleM
    exact quad_le_max_endpoints (by norm_num) h1mr_sq ha2_le_A2
  have hM_low : (r ^ 2) ^ 2 * twoDiskCircleM (r ^ 2) ((1 - r) ^ 2) ≤ twoDiskB3 A E ^ 2 := by
    rcases le_or_gt r 1 with hr1 | hr1
    · have h1r_le_A : 1 - r ≤ A := h1r_le_a.trans haA
      have heq_low :
          (r ^ 2) ^ 2 * twoDiskCircleM (r ^ 2) ((1 - r) ^ 2) =
            (r ^ 2 * (6 * (1 - r) ^ 2 + 4 * (1 - r) * r + r ^ 2)) ^ 2 := by
        unfold twoDiskCircleM; ring
      have hpos_le :
          r ^ 2 * (6 * (1 - r) ^ 2 + 4 * (1 - r) * r + r ^ 2) ≤ twoDiskB3 A E :=
        (pos_collinear_le_twoDiskBPos hA0 (by linarith) h1r_le_A hr0 hrE (by linarith)).trans
          (twoDiskBPos_le_B3 A E)
      rw [heq_low]
      exact pow_le_pow_left₀ (by positivity) hpos_le 2
    · have heq_low :
          (r ^ 2) ^ 2 * twoDiskCircleM (r ^ 2) ((1 - r) ^ 2) = twoDiskNegColF (r - 1) r ^ 2 := by
        unfold twoDiskNegColF twoDiskCircleM; ring
      have hmax_r1 : max (r - 1) 0 = r - 1 := max_eq_left (by linarith)
      have hr1_le_A : r - 1 ≤ A := ha_ge.trans haA
      have hneg_le : twoDiskNegColF (r - 1) r ≤ twoDiskB3 A E :=
        (neg_collinear_le_twoDiskBNeg hA0 (by linarith [hmax_r1]) hr1_le_A hr0 hr_rm).trans
          (twoDiskBNeg_le_B3 A E)
      rw [heq_low]
      exact pow_le_pow_left₀ (twoDiskNegColF_nonneg (r - 1) r) hneg_le 2
  have hM_high : (r ^ 2) ^ 2 * twoDiskCircleM (r ^ 2) (A ^ 2) ≤ twoDiskB3 A E ^ 2 := by
    have heq_high : (r ^ 2) ^ 2 * twoDiskCircleM (r ^ 2) (A ^ 2) = twoDiskCirclePoly A (r ^ 2) := by
      unfold twoDiskCirclePoly twoDiskCircleM; ring
    have h1A_le_r : 1 - A ≤ r := by linarith
    have hs_lo : (1 - A) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by linarith) h1A_le_r 2
    have hs_hi : r ^ 2 ≤ min (E ^ 2) ((1 + A) ^ 2) :=
      le_min (pow_le_pow_left₀ hr0 hrE 2) (pow_le_pow_left₀ hr0 (by linarith) 2)
    have hcirc_le := twoDiskCirclePoly_le_circBound_sq hA0 hA1 hs_lo hs_hi
    have hcirc_B3 : twoDiskCircBound A E ^ 2 ≤ twoDiskB3 A E ^ 2 :=
      pow_le_pow_left₀ (twoDiskCircBound_nonneg A E) (twoDiskCircBound_le_B3 A E) 2
    rw [heq_high]
    exact hcirc_le.trans hcirc_B3
  rw [hH_eq]
  calc
    (r ^ 2) ^ 2 * twoDiskCircleM (r ^ 2) (a ^ 2)
        ≤ (r ^ 2) ^ 2 *
            max (twoDiskCircleM (r ^ 2) ((1 - r) ^ 2)) (twoDiskCircleM (r ^ 2) (A ^ 2)) :=
        mul_le_mul_of_nonneg_left hM_le (by positivity)
    _ = max ((r ^ 2) ^ 2 * twoDiskCircleM (r ^ 2) ((1 - r) ^ 2))
          ((r ^ 2) ^ 2 * twoDiskCircleM (r ^ 2) (A ^ 2)) :=
        mul_max_of_nonneg _ _ (by positivity)
    _ ≤ twoDiskB3 A E ^ 2 := max_le hM_low hM_high

/-- **Lemma `j:finite:disk-response`, Bound `B₃` (`main.tex`, lines 2481–2504, 2524–2563).** -/
theorem norm_twoDiskRemainder_le_B3 {A E : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (_hE : 0 ≤ E)
    {g ψ : ℂ} (hg : ‖g‖ ≤ A) (hψ : ‖ψ‖ ≤ 1) (hd : ‖ψ - g‖ ≤ E) :
    ‖twoDiskRemainder g ψ‖ ≤ twoDiskB3 A E := by
  let δ : ℂ := ψ - g
  have hψ_eq : ψ = g + δ := by dsimp [δ]; ring
  let a := ‖g‖
  let r := ‖δ‖
  let u := g.re * δ.re + g.im * δ.im
  have ha0 : 0 ≤ a := norm_nonneg g
  have hr0 : 0 ≤ r := norm_nonneg δ
  have hu_sq : u ^ 2 ≤ a ^ 2 * r ^ 2 := by
    dsimp [u, a, r]
    rw [norm_sq_eq_re_sq_add_im_sq g, norm_sq_eq_re_sq_add_im_sq δ]
    have hid :
        (g.re ^ 2 + g.im ^ 2) * (δ.re ^ 2 + δ.im ^ 2) - (g.re * δ.re + g.im * δ.im) ^ 2 =
          (g.re * δ.im - g.im * δ.re) ^ 2 := by ring
    nlinarith [sq_nonneg (g.re * δ.im - g.im * δ.re)]
  have hu_abs : |u| ≤ a * r := by
    have hmul_nn : 0 ≤ a * r := mul_nonneg ha0 hr0
    have hsq : |u| ^ 2 ≤ (a * r) ^ 2 := by rw [sq_abs, mul_pow]; exact hu_sq
    nlinarith [abs_nonneg u]
  obtain ⟨hu_lo_ar, hu_hi_ar⟩ := abs_le.mp hu_abs
  have hu_disk : 2 * u ≤ 1 - a ^ 2 - r ^ 2 := by
    have hP_le : ‖g + δ‖ ^ 2 ≤ 1 := by rw [← hψ_eq]; nlinarith [norm_nonneg ψ]
    have hexp : ‖g + δ‖ ^ 2 = a ^ 2 + 2 * u + r ^ 2 := by
      dsimp [a, r, u]
      rw [norm_sq_eq_re_sq_add_im_sq (g + δ), norm_sq_eq_re_sq_add_im_sq g,
        norm_sq_eq_re_sq_add_im_sq δ]
      simp only [Complex.add_re, Complex.add_im]
      ring
    linarith
  have har_diff_sq : (a - r) ^ 2 ≤ 1 := by nlinarith
  have habs_ar : |a - r| ≤ 1 := by nlinarith [sq_abs (a - r), abs_nonneg (a - r)]
  have ha_ge_r_sub_one : r - 1 ≤ a := by linarith [(abs_le.mp habs_ar).1]
  have hr_le_one_add_a : r ≤ 1 + a := by linarith [(abs_le.mp habs_ar).2]
  have hr_rm : r ≤ min E (1 + A) := le_min hd (by linarith [hg])
  have ha_lo_neg : max (r - 1) 0 ≤ a := max_le ha_ge_r_sub_one ha0
  have hR_sq : ‖twoDiskRemainder g ψ‖ ^ 2 = (r ^ 2) ^ 2 * twoDiskH a (r ^ 2) u := by
    rw [hψ_eq, twoDiskRemainder_eq_delta_form, norm_mul, mul_pow, norm_pow]
    have hW := norm_sq_six_four_one_eq g δ
    dsimp only at hW
    unfold twoDiskH
    dsimp [a, r, u]
    rw [hW]
    ring
  let uLo := -(a * r)
  let uHi := min (a * r) ((1 - a ^ 2 - r ^ 2) / 2)
  have hu_le_uHi : u ≤ uHi := le_min hu_hi_ar (by linarith)
  have hH_le : twoDiskH a (r ^ 2) u ≤ max (twoDiskH a (r ^ 2) uLo) (twoDiskH a (r ^ 2) uHi) := by
    have heq : ∀ x : ℝ, twoDiskH a (r ^ 2) x =
        (36 * a ^ 4 + 4 * a ^ 2 * r ^ 2 + (r ^ 2) ^ 2) +
          (8 * (6 * a ^ 2 + r ^ 2)) * x + 24 * x ^ 2 := fun x => by unfold twoDiskH; ring
    rw [heq u, heq uLo, heq uHi]
    exact quad_le_max_endpoints (by norm_num) hu_lo_ar hu_le_uHi
  have hH_lo_sq : (r ^ 2) ^ 2 * twoDiskH a (r ^ 2) uLo ≤ twoDiskB3 A E ^ 2 := by
    have hH_lo_eq : (r ^ 2) ^ 2 * twoDiskH a (r ^ 2) uLo = twoDiskNegColF a r ^ 2 := by
      unfold twoDiskNegColF twoDiskH
      dsimp [uLo]
      ring
    have hF_le : twoDiskNegColF a r ≤ twoDiskB3 A E :=
      (neg_collinear_le_twoDiskBNeg hA0 ha_lo_neg hg hr0 hr_rm).trans (twoDiskBNeg_le_B3 A E)
    rw [hH_lo_eq]
    exact pow_le_pow_left₀ (twoDiskNegColF_nonneg a r) hF_le 2
  have hH_hi_sq : (r ^ 2) ^ 2 * twoDiskH a (r ^ 2) uHi ≤ twoDiskB3 A E ^ 2 := by
    rcases le_or_gt (a * r) ((1 - a ^ 2 - r ^ 2) / 2) with hcol | hcirc
    · have huHi_eq : uHi = a * r := min_eq_left hcol
      have har_sum_sq : (a + r) ^ 2 ≤ 1 := by linarith
      have har1 : a + r ≤ 1 := by nlinarith [add_nonneg ha0 hr0]
      have hH_pos_eq :
          (r ^ 2) ^ 2 * twoDiskH a (r ^ 2) (a * r) =
            (r ^ 2 * (6 * a ^ 2 + 4 * a * r + r ^ 2)) ^ 2 := by
        unfold twoDiskH; ring
      have hpos_le : r ^ 2 * (6 * a ^ 2 + 4 * a * r + r ^ 2) ≤ twoDiskB3 A E :=
        (pos_collinear_le_twoDiskBPos hA0 ha0 hg hr0 hd har1).trans (twoDiskBPos_le_B3 A E)
      rw [huHi_eq, hH_pos_eq]
      exact pow_le_pow_left₀ (by positivity) hpos_le 2
    · have huHi_eq : uHi = (1 - a ^ 2 - r ^ 2) / 2 := min_eq_right hcirc.le
      have har_gt1 : 1 < (a + r) ^ 2 := by linarith
      have har1 : 1 < a + r := by nlinarith [add_nonneg ha0 hr0]
      rw [huHi_eq]
      exact circle_branch_le_B3_sq hA0 hA1 ha0 hg hr0 hd ha_ge_r_sub_one har1
  have hR2_le : ‖twoDiskRemainder g ψ‖ ^ 2 ≤ twoDiskB3 A E ^ 2 := by
    rw [hR_sq]
    calc
      (r ^ 2) ^ 2 * twoDiskH a (r ^ 2) u
          ≤ (r ^ 2) ^ 2 * max (twoDiskH a (r ^ 2) uLo) (twoDiskH a (r ^ 2) uHi) :=
          mul_le_mul_of_nonneg_left hH_le (by positivity)
      _ = max ((r ^ 2) ^ 2 * twoDiskH a (r ^ 2) uLo)
            ((r ^ 2) ^ 2 * twoDiskH a (r ^ 2) uHi) :=
          mul_max_of_nonneg _ _ (by positivity)
      _ ≤ twoDiskB3 A E ^ 2 := max_le hH_lo_sq hH_hi_sq
  have hB3_nn := twoDiskB3_nonneg A E
  have hdiff_nn : 0 ≤ (twoDiskB3 A E - ‖twoDiskRemainder g ψ‖) *
      (twoDiskB3 A E + ‖twoDiskRemainder g ψ‖) := by
    have hexp : (twoDiskB3 A E - ‖twoDiskRemainder g ψ‖) *
        (twoDiskB3 A E + ‖twoDiskRemainder g ψ‖) =
        twoDiskB3 A E ^ 2 - ‖twoDiskRemainder g ψ‖ ^ 2 := by ring
    linarith
  by_contra hgt
  have hneg : twoDiskB3 A E - ‖twoDiskRemainder g ψ‖ < 0 := by linarith
  have hpos_sum : 0 < twoDiskB3 A E + ‖twoDiskRemainder g ψ‖ := by
    linarith [norm_nonneg (twoDiskRemainder g ψ)]
  have hprod_neg : (twoDiskB3 A E - ‖twoDiskRemainder g ψ‖) *
      (twoDiskB3 A E + ‖twoDiskRemainder g ψ‖) < 0 :=
    mul_neg_of_neg_of_pos hneg hpos_sum
  linarith

/-! ## 5. Convex Excess-Cell Remainder Models and Frequency Summation (`main.tex`, lines 2593–2616) -/

/-- Any affine function `e(η) = α + β * η` nonnegative at `L` and `U` satisfies
`0 ≤ e(η) ≤ max (e L) (e U)` throughout `η ∈ [L, U]` (`main.tex`, lines 2590–2593). -/
theorem affine_mem_Icc_zero_max_of_endpoints {α β L U η : ℝ}
    (heL : 0 ≤ α + β * L) (heU : 0 ≤ α + β * U) (hη : η ∈ Icc L U) :
    0 ≤ α + β * η ∧ α + β * η ≤ max (α + β * L) (α + β * U) := by
  rcases hη with ⟨hL, hU⟩
  rcases le_or_gt 0 β with hβ | hβ
  · refine ⟨by nlinarith, ?_⟩
    exact (show α + β * η ≤ α + β * U by nlinarith).trans (le_max_right _ _)
  · refine ⟨by nlinarith, ?_⟩
    exact (show α + β * η ≤ α + β * L by nlinarith).trans (le_max_left _ _)

/-- Frozen-`p` quadratic nonlinear remainder bound across an excess cell `η ∈ [L, U]`
(`main.tex`, eq. 2597): for `e(η) = α + β * η` nonnegative at `L` and `U`,
`E = max (e L) (e U)`, and `p = min 1 (A + E)`,
`‖ℛ(g, ψ)‖ ≤ (α + β * η)^2 * (p^2 + 2 p A + 3 A^2)` AND this function of `η` is convex on `[L, U]`. -/
theorem norm_twoDiskRemainder_le_frozenQuad_and_convex
    {A α β L U : ℝ} (hA : 0 ≤ A)
    (heL : 0 ≤ α + β * L) (heU : 0 ≤ α + β * U) :
    let E := max (α + β * L) (α + β * U)
    let p := twoDiskP A E
    let Q := fun η : ℝ => (α + β * η) ^ 2 * (p ^ 2 + 2 * p * A + 3 * A ^ 2)
    ConvexOn ℝ (Icc L U) Q ∧
      ∀ {η : ℝ}, η ∈ Icc L U → ∀ {g ψ : ℂ},
        ‖g‖ ≤ A → ‖ψ‖ ≤ 1 → ‖ψ - g‖ ≤ α + β * η →
        ‖twoDiskRemainder g ψ‖ ≤ Q η := by
  dsimp only
  set E := max (α + β * L) (α + β * U)
  set p := twoDiskP A E
  have hE_nn : 0 ≤ E := heL.trans (le_max_left _ _)
  have hp_nn : 0 ≤ p := le_min (by norm_num) (add_nonneg hA hE_nn)
  let C := p ^ 2 + 2 * p * A + 3 * A ^ 2
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨?_, ?_⟩
  · refine ⟨convex_Icc L U, ?_⟩
    intro x _ y _ a b ha hb hab
    have hid :
        a * ((α + β * x) ^ 2 * C) + b * ((α + β * y) ^ 2 * C) -
            (α + β * (a * x + b * y)) ^ 2 * C =
          C * a * b * β ^ 2 * (x - y) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      ring
    have hnn : 0 ≤ C * a * b * β ^ 2 * (x - y) ^ 2 := by positivity
    dsimp only [smul_eq_mul]
    linarith
  · intro η hη g ψ hg hψ hd
    obtain ⟨he_nn, he_le⟩ := affine_mem_Icc_zero_max_of_endpoints heL heU hη
    have hψp : ‖ψ‖ ≤ p := norm_le_twoDiskP hg hψ (hd.trans he_le)
    exact norm_twoDiskRemainder_le_quad hA hp_nn he_nn hg hψp hd

/-- Combined multi-frequency convex remainder bound (`main.tex`, lines 2608–2616):
summing per-frequency convex bounds `R_j(η)` with nonnegative weights `‖κ_j‖` yields a convex
upper bound on the combined real part of retained nonlinear and unretained complete fourth-power
differences. -/
theorem abs_re_sum_fourthPowerResponse_le {N : ℕ} (ℒ : Finset (Fin N))
    (κ : Fin N → ℂ) (R : Fin N → ℝ → ℝ) {L U : ℝ}
    (hconv : ∀ j : Fin N, ConvexOn ℝ (Icc L U) (R j)) :
    ConvexOn ℝ (Icc L U) (fun η : ℝ => ∑ j : Fin N, ‖κ j‖ * R j η) ∧
      ∀ {η : ℝ} (g ψ : Fin N → ℂ),
        (∀ j ∈ ℒ, ‖twoDiskRemainder (g j) (ψ j)‖ ≤ R j η) →
        (∀ j ∈ Finset.univ \ ℒ, ‖(ψ j) ^ 4 - (g j) ^ 4‖ ≤ R j η) →
        |(∑ j ∈ ℒ, κ j * twoDiskRemainder (g j) (ψ j)).re +
          (∑ j ∈ Finset.univ \ ℒ, κ j * ((ψ j) ^ 4 - (g j) ^ 4)).re| ≤
          ∑ j : Fin N, ‖κ j‖ * R j η := by
  refine ⟨?_, ?_⟩
  · -- Finite nonnegative-weighted sum of `ConvexOn` functions on `Icc L U`
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        ConvexOn ℝ (Icc L U) (fun η : ℝ => ‖κ j‖ * R j η) :=
      fun j _ => (hconv j).smul (norm_nonneg (κ j))
    refine ⟨convex_Icc L U, ?_⟩
    intro x hx y hy a b ha hb hab
    dsimp only [smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    simpa [smul_eq_mul] using (hterm j hj).2 hx hy ha hb hab
  · intro η g ψ hret hunret
    have hre :
        (∑ j ∈ ℒ, κ j * twoDiskRemainder (g j) (ψ j)).re +
            (∑ j ∈ Finset.univ \ ℒ, κ j * ((ψ j) ^ 4 - (g j) ^ 4)).re =
          (∑ j ∈ ℒ, κ j * twoDiskRemainder (g j) (ψ j) +
            ∑ j ∈ Finset.univ \ ℒ, κ j * ((ψ j) ^ 4 - (g j) ^ 4)).re :=
      (Complex.add_re _ _).symm
    rw [hre]
    calc
      |(∑ j ∈ ℒ, κ j * twoDiskRemainder (g j) (ψ j) +
          ∑ j ∈ Finset.univ \ ℒ, κ j * ((ψ j) ^ 4 - (g j) ^ 4)).re|
          ≤ ‖∑ j ∈ ℒ, κ j * twoDiskRemainder (g j) (ψ j) +
              ∑ j ∈ Finset.univ \ ℒ, κ j * ((ψ j) ^ 4 - (g j) ^ 4)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖∑ j ∈ ℒ, κ j * twoDiskRemainder (g j) (ψ j)‖ +
            ‖∑ j ∈ Finset.univ \ ℒ, κ j * ((ψ j) ^ 4 - (g j) ^ 4)‖ :=
          norm_add_le _ _
      _ ≤ (∑ j ∈ ℒ, ‖κ j * twoDiskRemainder (g j) (ψ j)‖) +
            (∑ j ∈ Finset.univ \ ℒ, ‖κ j * ((ψ j) ^ 4 - (g j) ^ 4)‖) :=
          add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ ≤ (∑ j ∈ ℒ, ‖κ j‖ * R j η) + (∑ j ∈ Finset.univ \ ℒ, ‖κ j‖ * R j η) := by
          refine add_le_add (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum fun j hj => ?_)
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hret j hj) (norm_nonneg _)
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hunret j hj) (norm_nonneg _)
      _ = ∑ j : Fin N, ‖κ j‖ * R j η := by
          have hdisj : Disjoint ℒ (Finset.univ \ ℒ) := disjoint_sdiff_self_right
          rw [← Finset.sum_union hdisj, Finset.union_sdiff_of_subset (Finset.subset_univ ℒ)]

end BerryEsseen
