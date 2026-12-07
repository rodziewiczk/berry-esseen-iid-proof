module

public import BerryEsseen.Certificates.AtlasPilot
public import BerryEsseen.Analysis.BernoulliRhoBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp

/-!
# Conditional-mean `K_1(V)` identity and rectangle monotonicity (`j:local:mom:K-error`)

Near a two-point law with positive-sign mass `p ∈ (0, 1)`, negative-sign mass
`q = 1 - p`, and conditional-mean variance `v = 1 - theta ∈ [2/3, 1]`, the
manuscript (`sections/core.tex`, eq. above `j:core:remainder`; `sections/acquisition.tex`,
anchor `j:local:mom:K-error`) evaluates the fourth-order signed moment combination

`K_1(X) = E[X |X|^3] - 3 E[X |X|] - (3/2) E[|X|^3] E[X^3]`

at the two-point conditional-mean variable `V = E[X | 1_{X > 0}]`, obtaining
`K_1(V) = -K(p, v)` with

`K(p, v) = (1 - 2 p) * (((3/2) v^3 - v^2) / (p (1 - p)) - 3 v^3 + v^2 + 3 v)`.

Combining the three kernel-checked univariate Bernstein certificates in
`BerryEsseen/Certificates/AtlasPilot.lean` (`CERT-ATLAS-A5-K-BRACE1`,
`CERT-ATLAS-A5-K-BRACE2`, and `CERT-ATLAS-A5-K-DV`), this module proves:

1. Exact algebraic agreement `K_1(V) = -K(p, v)` for any centered two-point law
   supported at `+b` (`b ≥ 0`, weight `p`) and `-a` (`a ≥ 0`, weight `1 - p`)
   with second moment `v`.
2. Strict positivity (`≥ 1`) of the inner brace across `p ∈ (0, 1)` and `v ∈ [2/3, 1]`.
3. Strict decrease of `p ↦ K(p, v)` across `(0, 1)` for every fixed `v ∈ [2/3, 1]`.
4. Strict increase of `v ↦ conditionalMeanKBrace p v` on `[2/3, 1]` for every
   `p ∈ (0, 1)` via the certified derivative lower bound `9 v^2 - 6 v + 3 ≥ 3 > 0`,
   yielding sign-branched monotonicity of `v ↦ K(p, v)` on `(0, 1/2]` and `[1/2, 1)`.
5. Exact rectangle-corner enclosures for both `K(p, v)` and `K_1(V) = -K(p, v)`
   on `[l, u] × [v_l, v_u]` when `0 < l ≤ u ≤ 1/2` or `1/2 ≤ l ≤ u < 1`.

The conditional-variance remainder identity `K_1(X) - K_1(V)` (`j:local:entry201:Kexact`)
for a general law `X` is a separate probabilistic step and is not claimed here.
-/

@[expose] public section

noncomputable section

namespace BerryEsseen

/-- The manuscript's signed moment combination
`K_1 = E[X |X|^3] - 3 * beta - (3/2) * rho * gamma` (`sections/core.tex`). -/
def k1FromMoments (eSignedFour beta rho gamma : ℝ) : ℝ :=
  eSignedFour - 3 * beta - (3 / 2 : ℝ) * rho * gamma

/-- Inner brace `((3/2) * v^3 - v^2) / (p * (1 - p)) - 3 * v^3 + v^2 + 3 * v`
appearing in `K(p, v)` at manuscript anchor `j:local:mom:K-error`. -/
def conditionalMeanKBrace (p v : ℝ) : ℝ :=
  ((3 / 2 : ℝ) * v ^ 3 - v ^ 2) / (p * (1 - p)) - 3 * v ^ 3 + v ^ 2 + 3 * v

/-- Conditional-mean formula `K(p, v) = (1 - 2 * p) * conditionalMeanKBrace p v`
at manuscript anchor `j:local:mom:K-error`, satisfying `K_1(V) = -K(p, v)`. -/
def conditionalMeanK (p v : ℝ) : ℝ :=
  (1 - 2 * p) * conditionalMeanKBrace p v

/-! ## Exact two-point identification `K_1(V) = -K(p, v)` -/

/-- For any two-point random variable taking `+b` (`b ≥ 0`) with probability `p ∈ (0, 1)`
and `-a` (`a ≥ 0`) with probability `1 - p`, if the law is centered
(`p * b = (1 - p) * a`) and has second moment `p * b^2 + (1 - p) * a^2 = v`,
its `K_1` moment functional equals `-conditionalMeanK p v`. -/
theorem twoPoint_k1FromMoments_eq_neg_conditionalMeanK
    {p a b v : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcenter : p * b = (1 - p) * a)
    (hvar : p * b ^ 2 + (1 - p) * a ^ 2 = v) :
    k1FromMoments
      (p * (b * |b| ^ 3) + (1 - p) * ((-a) * |-a| ^ 3))
      (p * (b * |b|) + (1 - p) * ((-a) * |-a|))
      (p * |b| ^ 3 + (1 - p) * |-a| ^ 3)
      (p * b ^ 3 + (1 - p) * (-a) ^ 3) =
      -conditionalMeanK p v := by
  have hp0 : p ≠ 0 := hp.1.ne'
  have hq0 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  rw [abs_of_nonneg hb, abs_neg, abs_of_nonneg ha]
  set m : ℝ := p * b
  have hb_eq : b = m / p := by
    dsimp [m]
    field_simp [hp0]
  have ha_eq : a = m / (1 - p) := by
    have hm : (1 - p) * a = m := hcenter.symm
    rw [← hm]
    field_simp [hq0]
  have hm2 : m ^ 2 = v * p * (1 - p) := by
    have hvar' : p * (m / p) ^ 2 + (1 - p) * (m / (1 - p)) ^ 2 = v := by
      rw [← hb_eq, ← ha_eq]
      exact hvar
    have hsimp : p * (m / p) ^ 2 + (1 - p) * (m / (1 - p)) ^ 2 = m ^ 2 / (p * (1 - p)) := by
      field_simp [hp0, hq0]
      ring
    rw [hsimp, div_eq_iff (mul_ne_zero hp0 hq0)] at hvar'
    linarith
  have h4 : p * (b * b ^ 3) + (1 - p) * (-a * a ^ 3) =
      (m ^ 2) ^ 2 * ((1 - p) ^ 3 - p ^ 3) / (p ^ 3 * (1 - p) ^ 3) := by
    rw [hb_eq, ha_eq]
    field_simp [hp0, hq0]
    ring
  have h2 : p * (b * b) + (1 - p) * (-a * a) =
      m ^ 2 * (1 - 2 * p) / (p * (1 - p)) := by
    rw [hb_eq, ha_eq]
    field_simp [hp0, hq0]
    ring
  have h33 : (p * b ^ 3 + (1 - p) * a ^ 3) * (p * b ^ 3 + (1 - p) * (-a) ^ 3) =
      (m ^ 2) ^ 3 * ((1 - p) ^ 4 - p ^ 4) / (p ^ 4 * (1 - p) ^ 4) := by
    rw [hb_eq, ha_eq]
    field_simp [hp0, hq0]
    ring
  unfold k1FromMoments conditionalMeanK conditionalMeanKBrace
  have hprod : (3 / 2 : ℝ) * (p * b ^ 3 + (1 - p) * a ^ 3) * (p * b ^ 3 + (1 - p) * (-a) ^ 3) =
      (3 / 2 : ℝ) * ((p * b ^ 3 + (1 - p) * a ^ 3) * (p * b ^ 3 + (1 - p) * (-a) ^ 3)) := by
    ring
  rw [h4, h2, hprod, h33, hm2]
  field_simp [hp0, hq0]
  ring

/-! ## Symmetry, midpoint vanishing, and brace positivity -/

/-- Reflection invariance of `conditionalMeanKBrace` under `p ↦ 1 - p`. -/
theorem conditionalMeanKBrace_symm (p v : ℝ) :
    conditionalMeanKBrace (1 - p) v = conditionalMeanKBrace p v := by
  unfold conditionalMeanKBrace
  have h : (1 - p) * (1 - (1 - p)) = p * (1 - p) := by ring
  rw [h]

/-- Antisymmetry of `conditionalMeanK` under `p ↦ 1 - p`. -/
theorem conditionalMeanK_symm (p v : ℝ) :
    conditionalMeanK (1 - p) v = -conditionalMeanK p v := by
  unfold conditionalMeanK
  rw [conditionalMeanKBrace_symm]
  ring

/-- `conditionalMeanK` vanishes identically at the symmetric midpoint `p = 1/2`. -/
theorem conditionalMeanK_one_half (v : ℝ) :
    conditionalMeanK (1 / 2) v = 0 := by
  unfold conditionalMeanK
  norm_num

/-- Combining `CERT-ATLAS-A5-K-BRACE1` (`≥ 0`) and `CERT-ATLAS-A5-K-BRACE2` (`≥ 1`),
the inner brace is at least `1` for every `p ∈ (0, 1)` and `v ∈ [2/3, 1]`. -/
theorem one_le_conditionalMeanKBrace {p v : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (2 / 3 : ℝ) 1) :
    1 ≤ conditionalMeanKBrace p v := by
  unfold conditionalMeanKBrace
  have hs : 0 < p * (1 - p) := mul_one_sub_pos_of_mem_Ioo hp
  have hb1 : 0 ≤ (3 / 2 : ℝ) * v ^ 3 - v ^ 2 := certAtlasA5KBrace1_nonneg hv
  have hb2 : 1 ≤ -3 * v ^ 3 + v ^ 2 + 3 * v := certAtlasA5KBrace2_ge_one hv
  have hdiv : 0 ≤ ((3 / 2 : ℝ) * v ^ 3 - v ^ 2) / (p * (1 - p)) := div_nonneg hb1 hs.le
  linarith

/-- Strict positivity of `conditionalMeanKBrace p v` for `p ∈ (0, 1)` and `v ∈ [2/3, 1]`. -/
theorem conditionalMeanKBrace_pos {p v : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (2 / 3 : ℝ) 1) :
    0 < conditionalMeanKBrace p v :=
  lt_of_lt_of_le zero_lt_one (one_le_conditionalMeanKBrace hp hv)

/-! ## Strict decrease in `p` across `(0, 1)` -/

/-- Partial-fraction decomposition `(1 - 2 p) / (p (1 - p)) = 1 / p - 1 / (1 - p)`
on `(0, 1)`. -/
theorem one_sub_two_div_mul_one_sub_eq {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - 2 * p) / (p * (1 - p)) = 1 / p - 1 / (1 - p) := by
  have hp0 : p ≠ 0 := hp.1.ne'
  have hq0 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  field_simp [hp0, hq0]
  ring

/-- The ratio `(1 - 2 p) / (p (1 - p))` is strictly decreasing across `(0, 1)`. -/
theorem strictAntiOn_one_sub_two_div_mul_one_sub :
    StrictAntiOn (fun p : ℝ => (1 - 2 * p) / (p * (1 - p))) (Set.Ioo 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hp_lt
  dsimp only
  rw [one_sub_two_div_mul_one_sub_eq hp₁, one_sub_two_div_mul_one_sub_eq hp₂]
  have h1 : 1 / p₂ < 1 / p₁ := one_div_lt_one_div_of_lt hp₁.1 hp_lt
  have h2 : 1 / (1 - p₁) < 1 / (1 - p₂) :=
    one_div_lt_one_div_of_lt (sub_pos.mpr hp₂.2) (by linarith)
  linarith

/-- For every fixed `v ∈ [2/3, 1]`, `p ↦ conditionalMeanK p v` is strictly
decreasing across `(0, 1)` (`CERT-ATLAS-A5-K-BRACE1` and `CERT-ATLAS-A5-K-BRACE2`). -/
theorem strictAntiOn_conditionalMeanK_fst {v : ℝ}
    (hv : v ∈ Set.Icc (2 / 3 : ℝ) 1) :
    StrictAntiOn (fun p => conditionalMeanK p v) (Set.Ioo 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hp_lt
  dsimp only
  have hsplit : ∀ p : ℝ, conditionalMeanK p v =
      ((1 - 2 * p) / (p * (1 - p))) * ((3 / 2 : ℝ) * v ^ 3 - v ^ 2) +
        (1 - 2 * p) * (-3 * v ^ 3 + v ^ 2 + 3 * v) := by
    intro p
    unfold conditionalMeanK conditionalMeanKBrace
    ring
  rw [hsplit p₁, hsplit p₂]
  have hrat : (1 - 2 * p₂) / (p₂ * (1 - p₂)) < (1 - 2 * p₁) / (p₁ * (1 - p₁)) :=
    strictAntiOn_one_sub_two_div_mul_one_sub hp₁ hp₂ hp_lt
  have hb1 : 0 ≤ (3 / 2 : ℝ) * v ^ 3 - v ^ 2 := certAtlasA5KBrace1_nonneg hv
  have hb2 : 0 < -3 * v ^ 3 + v ^ 2 + 3 * v := certAtlasA5KBrace2_pos hv
  have hterm1 : ((1 - 2 * p₂) / (p₂ * (1 - p₂))) * ((3 / 2 : ℝ) * v ^ 3 - v ^ 2) ≤
      ((1 - 2 * p₁) / (p₁ * (1 - p₁))) * ((3 / 2 : ℝ) * v ^ 3 - v ^ 2) :=
    mul_le_mul_of_nonneg_right hrat.le hb1
  have hterm2 : (1 - 2 * p₂) * (-3 * v ^ 3 + v ^ 2 + 3 * v) <
      (1 - 2 * p₁) * (-3 * v ^ 3 + v ^ 2 + 3 * v) :=
    mul_lt_mul_of_pos_right (by linarith) hb2
  linarith

/-! ## Certified `v`-derivative and monotonicity on `[2/3, 1]` -/

/-- AM-GM bound `p * (1 - p) ≤ 1 / 4` for every real `p`. -/
theorem mul_one_sub_le_one_fourth (p : ℝ) :
    p * (1 - p) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (p - 1 / 2)]

/-- Exact `v`-derivative of `conditionalMeanKBrace p`. -/
theorem hasDerivAt_conditionalMeanKBrace (p v : ℝ) :
    HasDerivAt (conditionalMeanKBrace p)
      (((9 / 2 : ℝ) * v ^ 2 - 2 * v) / (p * (1 - p)) - 9 * v ^ 2 + 2 * v + 3) v := by
  unfold conditionalMeanKBrace
  have hv1 : HasDerivAt (fun x : ℝ => x) 1 v := hasDerivAt_id v
  have hv2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * v) v := by
    have h : (fun x : ℝ => x ^ 2) = (fun x : ℝ => x) * (fun x : ℝ => x) := by
      ext x; simp only [Pi.mul_apply]; ring
    rw [h]
    exact (hv1.mul hv1).congr_deriv (by ring)
  have hv3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * v ^ 2) v := by
    have h : (fun x : ℝ => x ^ 3) = (fun x : ℝ => x ^ 2) * (fun x : ℝ => x) := by
      ext x; simp only [Pi.mul_apply]; ring
    rw [h]
    exact (hv2.mul hv1).congr_deriv (by ring)
  have hnum : HasDerivAt (fun x : ℝ => (3 / 2 : ℝ) * x ^ 3 - x ^ 2)
      ((9 / 2 : ℝ) * v ^ 2 - 2 * v) v :=
    ((hv3.const_mul (3 / 2 : ℝ)).sub hv2).congr_deriv (by ring)
  have hdiv : HasDerivAt (fun x : ℝ => ((3 / 2 : ℝ) * x ^ 3 - x ^ 2) / (p * (1 - p)))
      (((9 / 2 : ℝ) * v ^ 2 - 2 * v) / (p * (1 - p))) v :=
    hnum.div_const (p * (1 - p))
  have htail : HasDerivAt
      (fun x : ℝ => ((3 / 2 : ℝ) * x ^ 3 - x ^ 2) / (p * (1 - p)) - 3 * x ^ 3 + x ^ 2 + 3 * x)
      (((9 / 2 : ℝ) * v ^ 2 - 2 * v) / (p * (1 - p)) - 3 * (3 * v ^ 2) + 2 * v + 3 * 1) v :=
    ((hdiv.sub (hv3.const_mul 3)).add hv2).add (hv1.const_mul 3)
  exact htail.congr_deriv (by ring)

/-- Manuscript lower bound `9 * v^2 - 6 * v + 3 ≤ deriv (conditionalMeanKBrace p) v`
for `p ∈ (0, 1)` and `v ∈ [2/3, 1]` (`j:local:mom:K-error`). -/
theorem certAtlasA5KDvPoly_le_deriv_conditionalMeanKBrace {p v : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (2 / 3 : ℝ) 1) :
    9 * v ^ 2 - 6 * v + 3 ≤ deriv (conditionalMeanKBrace p) v := by
  rw [(hasDerivAt_conditionalMeanKBrace p v).deriv]
  have hs_pos : 0 < p * (1 - p) := mul_one_sub_pos_of_mem_Ioo hp
  have hs_le : p * (1 - p) ≤ 1 / 4 := mul_one_sub_le_one_fourth p
  set num : ℝ := (9 / 2 : ℝ) * v ^ 2 - 2 * v
  have hnum_nonneg : 0 ≤ num := by
    have hfac : num = v * ((9 / 2 : ℝ) * v - 2) := by
      dsimp [num]
      ring
    rw [hfac]
    exact mul_nonneg (by linarith [hv.1]) (by linarith [hv.1])
  have hfour : 4 * num ≤ num / (p * (1 - p)) := by
    rw [le_div_iff₀ hs_pos]
    have hdiff : num - 4 * num * (p * (1 - p)) = num * (1 - 4 * (p * (1 - p))) := by ring
    have hprod : 0 ≤ num * (1 - 4 * (p * (1 - p))) :=
      mul_nonneg hnum_nonneg (by linarith [hs_le])
    linarith
  have hid : 4 * num - 9 * v ^ 2 + 2 * v + 3 = 9 * v ^ 2 - 6 * v + 3 := by
    dsimp [num]
    ring
  linarith

/-- For every `p ∈ (0, 1)`, `v ↦ conditionalMeanKBrace p v` is strictly increasing
on `[2/3, 1]`, proved via `CERT-ATLAS-A5-K-DV` and the Mean Value Theorem. -/
theorem strictMonoOn_conditionalMeanKBrace_snd {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (conditionalMeanKBrace p) (Set.Icc (2 / 3 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (2 / 3 : ℝ) 1)
  · intro v _
    exact (hasDerivAt_conditionalMeanKBrace p v).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Icc] at hv
    have hv_icc : v ∈ Set.Icc (2 / 3 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
    exact lt_of_lt_of_le (certAtlasA5KDv_pos hv_icc)
      (certAtlasA5KDvPoly_le_deriv_conditionalMeanKBrace hp hv_icc)

/-- For `p ∈ (0, 1/2)`, `v ↦ conditionalMeanK p v` is strictly increasing on `[2/3, 1]`. -/
theorem strictMonoOn_conditionalMeanK_snd_of_lt_half {p : ℝ}
    (hp0 : 0 < p) (hphalf : p < 1 / 2) :
    StrictMonoOn (conditionalMeanK p) (Set.Icc (2 / 3 : ℝ) 1) := by
  intro v₁ hv₁ v₂ hv₂ hv_lt
  unfold conditionalMeanK
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  have hbrace := strictMonoOn_conditionalMeanKBrace_snd hp hv₁ hv₂ hv_lt
  exact mul_lt_mul_of_pos_left hbrace (by linarith)

/-- For `p ∈ (0, 1/2]`, `v ↦ conditionalMeanK p v` is monotone nondecreasing on `[2/3, 1]`. -/
theorem monotoneOn_conditionalMeanK_snd_of_le_half {p : ℝ}
    (hp0 : 0 < p) (hphalf : p ≤ 1 / 2) :
    MonotoneOn (conditionalMeanK p) (Set.Icc (2 / 3 : ℝ) 1) := by
  intro v₁ hv₁ v₂ hv₂ hv_le
  unfold conditionalMeanK
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  have hbrace := (strictMonoOn_conditionalMeanKBrace_snd hp).monotoneOn hv₁ hv₂ hv_le
  exact mul_le_mul_of_nonneg_left hbrace (by linarith)

/-- For `p ∈ (1/2, 1)`, `v ↦ conditionalMeanK p v` is strictly decreasing on `[2/3, 1]`. -/
theorem strictAntiOn_conditionalMeanK_snd_of_gt_half {p : ℝ}
    (hphalf : 1 / 2 < p) (hp1 : p < 1) :
    StrictAntiOn (conditionalMeanK p) (Set.Icc (2 / 3 : ℝ) 1) := by
  intro v₁ hv₁ v₂ hv₂ hv_lt
  unfold conditionalMeanK
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hp1⟩
  have hbrace := strictMonoOn_conditionalMeanKBrace_snd hp hv₁ hv₂ hv_lt
  exact mul_lt_mul_of_neg_left hbrace (by linarith)

/-- For `p ∈ [1/2, 1)`, `v ↦ conditionalMeanK p v` is monotone nonincreasing on `[2/3, 1]`. -/
theorem antitoneOn_conditionalMeanK_snd_of_ge_half {p : ℝ}
    (hphalf : 1 / 2 ≤ p) (hp1 : p < 1) :
    AntitoneOn (conditionalMeanK p) (Set.Icc (2 / 3 : ℝ) 1) := by
  intro v₁ hv₁ v₂ hv₂ hv_le
  unfold conditionalMeanK
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hp1⟩
  have hbrace := (strictMonoOn_conditionalMeanKBrace_snd hp).monotoneOn hv₁ hv₂ hv_le
  exact mul_le_mul_of_nonpos_left hbrace (by linarith)

/-! ## Rectangle-corner enclosures (`j:local:mom:K-error`) -/

/-- Exact rectangle-endpoint enclosure for `conditionalMeanK p v` on `[l, u] × [v_l, v_u]`
in the lower probability half `0 < l ≤ u ≤ 1/2`, `2/3 ≤ v_l ≤ v_u ≤ 1`. -/
theorem conditionalMeanK_mem_Icc_of_le_half
    {l u v_l v_u p v : ℝ}
    (hl : 0 < l) (hu : u ≤ 1 / 2)
    (hp : p ∈ Set.Icc l u)
    (hvl : 2 / 3 ≤ v_l) (hvu : v_u ≤ 1)
    (hv : v ∈ Set.Icc v_l v_u) :
    conditionalMeanK u v_l ≤ conditionalMeanK p v ∧
      conditionalMeanK p v ≤ conditionalMeanK l v_u := by
  have hlu : l ≤ u := hp.1.trans hp.2
  have hv_mem : v ∈ Set.Icc (2 / 3 : ℝ) 1 := ⟨hvl.trans hv.1, hv.2.trans hvu⟩
  have hvl_mem : v_l ∈ Set.Icc (2 / 3 : ℝ) 1 := ⟨hvl, (hv.1.trans hv.2).trans hvu⟩
  have hvu_mem : v_u ∈ Set.Icc (2 / 3 : ℝ) 1 := ⟨hvl.trans (hv.1.trans hv.2), hvu⟩
  have hp_ioo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hl hp.1, by linarith [hp.2, hu]⟩
  have hl_ioo : l ∈ Set.Ioo (0 : ℝ) 1 := ⟨hl, by linarith [hlu, hu]⟩
  have hu_ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hl hlu, by linarith [hu]⟩
  have hp_anti := (strictAntiOn_conditionalMeanK_fst hv_mem).antitoneOn
  have hlow_v : conditionalMeanK u v_l ≤ conditionalMeanK u v :=
    monotoneOn_conditionalMeanK_snd_of_le_half hu_ioo.1 hu hvl_mem hv_mem hv.1
  have hlow_p : conditionalMeanK u v ≤ conditionalMeanK p v :=
    hp_anti hp_ioo hu_ioo hp.2
  have hhigh_p : conditionalMeanK p v ≤ conditionalMeanK l v :=
    hp_anti hl_ioo hp_ioo hp.1
  have hhigh_v : conditionalMeanK l v ≤ conditionalMeanK l v_u :=
    monotoneOn_conditionalMeanK_snd_of_le_half hl (hlu.trans hu) hv_mem hvu_mem hv.2
  exact ⟨hlow_v.trans hlow_p, hhigh_p.trans hhigh_v⟩

/-- Exact rectangle-endpoint enclosure for `K_1(V) = -conditionalMeanK p v` on
`[l, u] × [v_l, v_u]` when `0 < l ≤ u ≤ 1/2` and `2/3 ≤ v_l ≤ v_u ≤ 1`
(`j:local:mom:K-error`). -/
theorem neg_conditionalMeanK_mem_Icc_of_le_half
    {l u v_l v_u p v : ℝ}
    (hl : 0 < l) (hu : u ≤ 1 / 2)
    (hp : p ∈ Set.Icc l u)
    (hvl : 2 / 3 ≤ v_l) (hvu : v_u ≤ 1)
    (hv : v ∈ Set.Icc v_l v_u) :
    -conditionalMeanK l v_u ≤ -conditionalMeanK p v ∧
      -conditionalMeanK p v ≤ -conditionalMeanK u v_l := by
  obtain ⟨h1, h2⟩ := conditionalMeanK_mem_Icc_of_le_half hl hu hp hvl hvu hv
  exact ⟨neg_le_neg h2, neg_le_neg h1⟩

/-- Symmetric rectangle-endpoint enclosure for `conditionalMeanK p v` on
`[l, u] × [v_l, v_u]` in the upper probability half `1/2 ≤ l ≤ u < 1`,
`2/3 ≤ v_l ≤ v_u ≤ 1`. -/
theorem conditionalMeanK_mem_Icc_of_ge_half
    {l u v_l v_u p v : ℝ}
    (hl : 1 / 2 ≤ l) (hu : u < 1)
    (hp : p ∈ Set.Icc l u)
    (hvl : 2 / 3 ≤ v_l) (hvu : v_u ≤ 1)
    (hv : v ∈ Set.Icc v_l v_u) :
    conditionalMeanK u v_u ≤ conditionalMeanK p v ∧
      conditionalMeanK p v ≤ conditionalMeanK l v_l := by
  have hp' : 1 - p ∈ Set.Icc (1 - u) (1 - l) := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  obtain ⟨h1, h2⟩ := conditionalMeanK_mem_Icc_of_le_half
    (l := 1 - u) (u := 1 - l) (by linarith) (by linarith) hp' hvl hvu hv
  rw [conditionalMeanK_symm, conditionalMeanK_symm] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Symmetric rectangle-endpoint enclosure for `K_1(V) = -conditionalMeanK p v` on
`[l, u] × [v_l, v_u]` when `1/2 ≤ l ≤ u < 1` and `2/3 ≤ v_l ≤ v_u ≤ 1`
(`j:local:mom:K-error`). -/
theorem neg_conditionalMeanK_mem_Icc_of_ge_half
    {l u v_l v_u p v : ℝ}
    (hl : 1 / 2 ≤ l) (hu : u < 1)
    (hp : p ∈ Set.Icc l u)
    (hvl : 2 / 3 ≤ v_l) (hvu : v_u ≤ 1)
    (hv : v ∈ Set.Icc v_l v_u) :
    -conditionalMeanK l v_l ≤ -conditionalMeanK p v ∧
      -conditionalMeanK p v ≤ -conditionalMeanK u v_u := by
  obtain ⟨h1, h2⟩ := conditionalMeanK_mem_Icc_of_ge_half hl hu hp hvl hvu hv
  exact ⟨neg_le_neg h2, neg_le_neg h1⟩

end BerryEsseen
