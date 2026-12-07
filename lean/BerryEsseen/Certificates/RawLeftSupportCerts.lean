module

public import BerryEsseen.Certificates.Bernstein
public import BerryEsseen.Analysis.GaussianFifthExpansion
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum

/-!
# A complete rational support certificate for the raw-left cap box

Four exact Bernstein identities hold on the entire closed interval [3,9/2].
Two negative-coefficient expansions cover the remaining ray. The rational
constants are outward bounds for all n >= 47. This file proves the scalar
inequalities only: the moment and predecessor caps for an actual optimizer
must be supplied separately. The data were discovered by rational arithmetic;
their identities and positivity are checked by Lean, not by an external oracle.
-/

@[expose] public section
noncomputable section
namespace BerryEsseen

/-- Rational upper fifth-order B coefficient: 339/50 < sqrt(46). -/
def rawLeftB (u : ℝ) : ℝ := (u^4-6*u^2+3)/(24*(339/50))

/-- Upper fifth-order D coefficient at the smallest predecessor variance. -/
def rawLeftD (u : ℝ) : ℝ := (u^5-15*u)/(120*46)

def rawLeftW (u : ℝ) : ℝ := gaussianFifthA u-15*rawLeftD u/2

/-- Frozen target for the unbounded band n >= 47, whose D lower bound is zero. -/
def rawLeftT (u : ℝ) : ℝ := gaussianFifthA u+9*(rawLeftB u)^2/(4*rawLeftW u)

def rawLeftError (u : ℝ) : ℝ :=
  51*u^6/(14400*46*(339/50))+51*(3*u^2-2)/(960*46*(339/50))+u/(8*46^2)

/-- Same-law contact polynomial for rho <= 1.39, |beta| <= .43. -/
def rawLeftQ (u : ℝ) : ℝ :=
  -u^3+(3/2)*(139/100)*u^2+3*(43/100)*u+(48/125)*(139/100)/47

def rawLeftGuard (u : ℝ) : ℝ :=
  (gaussianFifthA u/2-3*rawLeftD u-2*rawLeftB u)*rawLeftW u+9*(rawLeftB u)^2/4

/-- Denominator-cleared support envelope; W is proved positive before division. -/
def rawLeftClearedEnvelope (u : ℝ) : ℝ :=
  (2/5)*(253/250)^3*(gaussianFifthA u*rawLeftW u+9*(rawLeftB u)^2/4)+
  ((253/250)^3*rawLeftError u+(819/2000)*rawLeftQ u+
    (139/100)*(253/250)*(19/100))*rawLeftW u

def rawLeftFifthEnvelope (u : ℝ) : ℝ :=
  (253/250)^3*((2/5)*rawLeftT u+rawLeftError u)+
  (819/2000)*rawLeftQ u+(139/100)*(253/250)*(19/100)

def rawLeftCoarseEnvelope (u : ℝ) : ℝ :=
  u^3/15+u/5+1/4+(819/2000)*rawLeftQ u+(139/100)*(253/250)*(19/100)

private def rawLeftQCoeffs : Fin 4 → ℚ := ![5115531/1175000, 12870531/1175000, 106877499/4700000, 202510749/4700000]

theorem rawLeft_minusQ_pos {u : ℝ} (hu : u ∈ Set.Icc (3 : ℝ) (9/2)) :
    0 < -rawLeftQ u := by
  have hid (t : ℝ) : (fun u => -rawLeftQ u)
      (((3 : ℚ) : ℝ) + (((9/2 : ℚ) : ℝ) - ((3 : ℚ) : ℝ))*t) =
      bernsteinExpansion 3 (fun i => (rawLeftQCoeffs i : ℝ)) t := by
    dsimp only [rawLeftClearedEnvelope, rawLeftGuard, rawLeftW, rawLeftB, rawLeftD,
      rawLeftError, rawLeftQ, gaussianFifthA]
    unfold rawLeftQCoeffs bernsteinExpansion bernsteinBasis
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num [Nat.choose]
    ring
  have hc (i : Fin 4) : (1 : ℚ) ≤ rawLeftQCoeffs i := by
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    norm_num [rawLeftQCoeffs]
  exact bernstein_pos_on_Icc_rat (f := (fun u => -rawLeftQ u)) (a := 3) (b := 9/2) (m := 1)
    (by norm_num) hid (by norm_num) hc (by norm_num at hu ⊢; exact hu)

private def rawLeftWCoeffs : Fin 6 → ℚ := ![1005/368, 13881/3680, 74601/14720, 195303/29440, 498369/58880, 247815/23552]

theorem rawLeftW_pos {u : ℝ} (hu : u ∈ Set.Icc (3 : ℝ) (9/2)) :
    0 < rawLeftW u := by
  have hid (t : ℝ) : rawLeftW
      (((3 : ℚ) : ℝ) + (((9/2 : ℚ) : ℝ) - ((3 : ℚ) : ℝ))*t) =
      bernsteinExpansion 5 (fun i => (rawLeftWCoeffs i : ℝ)) t := by
    dsimp only [rawLeftClearedEnvelope, rawLeftGuard, rawLeftW, rawLeftB, rawLeftD,
      rawLeftError, rawLeftQ, gaussianFifthA]
    unfold rawLeftWCoeffs bernsteinExpansion bernsteinBasis
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num [Nat.choose]
    ring
  have hc (i : Fin 6) : (1 : ℚ) ≤ rawLeftWCoeffs i := by
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    norm_num [rawLeftWCoeffs]
  exact bernstein_pos_on_Icc_rat (f := rawLeftW) (a := 3) (b := 9/2) (m := 1)
    (by norm_num) hid (by norm_num) hc (by norm_num at hu ⊢; exact hu)

private def rawLeftGuardCoeffs : Fin 11 → ℚ := ![2483234889/864614528, 165570015967/43230726400, 435638184441/86461452800, 282677610917/43230726400, 20263332337023/2420920678400, 2046507744269/193673654272, 9098852286823/691691622400, 178687737161507/11067065958400, 432438895646681/22134131916800, 1031731140032163/44268263833600, 97089445808477/3541461106688]

theorem rawLeftGuard_pos {u : ℝ} (hu : u ∈ Set.Icc (3 : ℝ) (9/2)) :
    0 < rawLeftGuard u := by
  have hid (t : ℝ) : rawLeftGuard
      (((3 : ℚ) : ℝ) + (((9/2 : ℚ) : ℝ) - ((3 : ℚ) : ℝ))*t) =
      bernsteinExpansion 10 (fun i => (rawLeftGuardCoeffs i : ℝ)) t := by
    dsimp only [rawLeftClearedEnvelope, rawLeftGuard, rawLeftW, rawLeftB, rawLeftD,
      rawLeftError, rawLeftQ, gaussianFifthA]
    unfold rawLeftGuardCoeffs bernsteinExpansion bernsteinBasis
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num [Nat.choose]
    ring
  have hc (i : Fin 11) : (1 : ℚ) ≤ rawLeftGuardCoeffs i := by
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    norm_num [rawLeftGuardCoeffs]
  exact bernstein_pos_on_Icc_rat (f := rawLeftGuard) (a := 3) (b := 9/2) (m := 1)
    (by norm_num) hid (by norm_num) hc (by norm_num at hu ⊢; exact hu)

private def rawLeftMarginCoeffs : Fin 12 → ℚ := ![74500353508132133/110426312000000000, 1642980480412357143/759180895000000000, 268948884267649443223/60734471600000000000, 938057332373164768203/121468943200000000000, 6004865974050874976711/485875772800000000000, 20363816972805309879311/1088361731072000000000, 59245140374322015221903/2176723462144000000000, 74609661727722351717049/1943503091200000000000, 1642017084674289176156613/31096049459200000000000, 4422494465730135281719247/62192098918400000000000, 2338752779002920539049609/24876839567360000000000, 110607903211199379874973/904612347904000000000]

theorem rawLeft_minusCleared_pos {u : ℝ} (hu : u ∈ Set.Icc (3 : ℝ) (9/2)) :
    0 < -rawLeftClearedEnvelope u := by
  have hid (t : ℝ) : (fun u => -rawLeftClearedEnvelope u)
      (((3 : ℚ) : ℝ) + (((9/2 : ℚ) : ℝ) - ((3 : ℚ) : ℝ))*t) =
      bernsteinExpansion 11 (fun i => (rawLeftMarginCoeffs i : ℝ)) t := by
    dsimp only [rawLeftClearedEnvelope, rawLeftGuard, rawLeftW, rawLeftB, rawLeftD,
      rawLeftError, rawLeftQ, gaussianFifthA]
    unfold rawLeftMarginCoeffs bernsteinExpansion bernsteinBasis
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num [Nat.choose]
    ring
  have hc (i : Fin 12) : (1/2 : ℚ) ≤ rawLeftMarginCoeffs i := by
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    norm_num [rawLeftMarginCoeffs]
  exact bernstein_pos_on_Icc_rat (f := (fun u => -rawLeftClearedEnvelope u)) (a := 3) (b := 9/2) (m := 1/2)
    (by norm_num) hid (by norm_num) hc (by norm_num at hu ⊢; exact hu)

/-- Positive rational lower square root and upper support scale, with signs explicit. -/
theorem rawLeft_rounding :
    (0 : ℝ) < 339/50 ∧ (339/50 : ℝ)^2 ≤ 46 ∧
    (0 : ℝ) < 253/250 ∧ (47/46 : ℝ) < (253/250 : ℝ)^2 := by norm_num

/-- The sign conditions for the fifth-order coefficients hold on the whole
raw-left exclusion region, including its boundary u = 3. -/
theorem rawLeft_numerators_nonneg {u : ℝ} (hu : 3 ≤ u) :
    0 ≤ gaussianFifthA u ∧ 0 ≤ u^4-6*u^2+3 ∧ 0 ≤ u^5-15*u := by
  have hu0 : 0 ≤ u := by linarith
  have h2 : 9 ≤ u^2 := by nlinarith
  have h4 : 81 ≤ u^4 := by nlinarith [sq_nonneg (u^2-9)]
  have ha := mul_nonneg hu0 (show 0 ≤ u^2-3 by linarith)
  have hd := mul_nonneg hu0 (show 0 ≤ u^4-15 by linarith)
  refine ⟨?_, ?_, ?_⟩
  · unfold gaussianFifthA
    nlinarith only [ha]
  · nlinarith [sq_nonneg (u^2-9)]
  · nlinarith only [hd]

theorem rawLeft_coefficient_signs {u : ℝ} (hu : 3 ≤ u) :
    0 ≤ gaussianFifthA u ∧ 0 ≤ rawLeftB u ∧ 0 ≤ rawLeftD u := by
  obtain ⟨ha,hb,hd⟩ := rawLeft_numerators_nonneg hu
  refine ⟨ha, ?_, ?_⟩
  · unfold rawLeftB
    exact div_nonneg hb (by norm_num)
  · unfold rawLeftD
    exact div_nonneg hd (by norm_num)

theorem rawLeftQ_neg_on_interval {u : ℝ} (hu : u ∈ Set.Icc (3 : ℝ) (9/2)) :
    rawLeftQ u < 0 := by linarith only [rawLeft_minusQ_pos hu]

theorem rawLeft_guard {u : ℝ} (hu : u ∈ Set.Icc (3 : ℝ) (9/2)) :
    gaussianFifthA u/2+2*rawLeftB u+3*rawLeftD u ≤ rawLeftT u := by
  have hw := rawLeftW_pos hu
  have hg := rawLeftGuard_pos hu
  have hid : (rawLeftT u-(gaussianFifthA u/2+2*rawLeftB u+3*rawLeftD u))*
      rawLeftW u = rawLeftGuard u := by
    unfold rawLeftT rawLeftGuard
    field_simp [ne_of_gt hw]
    ring
  nlinarith only [hw,hg,hid]

theorem rawLeft_fifthEnvelope_neg {u : ℝ} (hu : u ∈ Set.Icc (3 : ℝ) (9/2)) :
    rawLeftFifthEnvelope u < 0 := by
  have hw := rawLeftW_pos hu
  have hg := rawLeft_minusCleared_pos hu
  have hid : rawLeftFifthEnvelope u*rawLeftW u = rawLeftClearedEnvelope u := by
    unfold rawLeftFifthEnvelope rawLeftClearedEnvelope rawLeftT
    field_simp [ne_of_gt hw]
    ring
  nlinarith only [hw,hg,hid]

/-- The contact polynomial is strictly negative on the entire outer ray. -/
theorem rawLeftQ_neg_on_ray {u : ℝ} (hu : 9/2 ≤ u) : rawLeftQ u < 0 := by
  have hy : 0 ≤ u-9/2 := sub_nonneg.mpr hu
  have hid : -rawLeftQ u = 202510749/4700000+(8139/200)*(u-9/2)+
      (2283/200)*(u-9/2)^2+(u-9/2)^3 := by
    unfold rawLeftQ
    ring
  have hp : 0 < -rawLeftQ u := by rw [hid]; positivity
  linarith only [hp]

/-- The coarse Gaussian bound excludes the entire ray, not just sampled points. -/
theorem rawLeft_coarseEnvelope_neg {u : ℝ} (hu : 9/2 ≤ u) :
    rawLeftCoarseEnvelope u < 0 := by
  have hy : 0 ≤ u-9/2 := sub_nonneg.mpr hu
  have hid : -rawLeftCoarseEnvelope u = 95428972951/9400000000+
      (4965841/400000)*(u-9/2)+(1509777/400000)*(u-9/2)^2+
      (2057/6000)*(u-9/2)^3 := by
    unfold rawLeftCoarseEnvelope rawLeftQ
    ring
  have hp : 0 < -rawLeftCoarseEnvelope u := by rw [hid]; positivity
  linarith only [hp]

end BerryEsseen
