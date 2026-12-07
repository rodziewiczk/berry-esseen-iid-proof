module

public import BerryEsseen.Certificates.Bernstein
public import BerryEsseen.Analysis.GaussianBandBounds
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum

/-!
# Initial support radius 3.84: one exact certificate for every n >= 43

One closed Bernstein cell [96/25,9/2] and a cubic outer-ray identity
establish the scalar support exclusion for rho <= 37/20, |beta| <= 13/20,
C_n >= 819/2000 and zero predecessor loss. The Gaussian envelope uses one
unbounded index band, so no finite largest index or limiting argument enters.
The moment caps are explicit inputs to the later actual-law application;
this certificate does not acquire rho <= 37/20.

Discovery uses exact rational arithmetic. Lean verifies the polynomial
identities, positive coefficients, denominators, coverage and ray signs.
-/

@[expose] public section
noncomputable section
namespace BerryEsseen

/-- Outward coefficient using 162/25 < sqrt(42). -/
def initialSupportB (u : ℝ) : ℝ := (u^4-6*u^2+3)/(24*(162/25))

def initialSupportD (u : ℝ) : ℝ := (u^5-15*u)/(120*42)

def initialSupportW (u : ℝ) : ℝ := gaussianFifthA u-15*initialSupportD u/2

/-- The favorable lower D coefficient is zero on the unbounded band. -/
def initialSupportT (u : ℝ) : ℝ :=
  gaussianFifthA u+9*(initialSupportB u)^2/(4*initialSupportW u)

def initialSupportError (u : ℝ) : ℝ :=
  51*u^6/(14400*42*(162/25))+51*(3*u^2-2)/(960*42*(162/25))+u/(8*42^2)

def initialSupportQ (u : ℝ) : ℝ :=
  -u^3+(3/2)*(37/20)*u^2+3*(13/20)*u+(48/125)*(37/20)/43

def initialSupportGuard (u : ℝ) : ℝ :=
  (gaussianFifthA u/2-3*initialSupportD u-2*initialSupportB u)*initialSupportW u+
    9*(initialSupportB u)^2/4

/-- The denominator is proved positive before it is cleared. -/
def initialSupportClearedEnvelope (u : ℝ) : ℝ :=
  (2/5)*(3162/3125)^3*(gaussianFifthA u*initialSupportW u+
    9*(initialSupportB u)^2/4)+
  ((3162/3125)^3*initialSupportError u+(819/2000)*initialSupportQ u)*initialSupportW u

def initialSupportFifthEnvelope (u : ℝ) : ℝ :=
  (3162/3125)^3*((2/5)*initialSupportT u+initialSupportError u)+
    (819/2000)*initialSupportQ u

def initialSupportCoarseEnvelope (u : ℝ) : ℝ :=
  u^3/15+u/5+1/4+(819/2000)*initialSupportQ u

private def initialSupportQCoeffs : Fin 4 → ℚ := ![5509068/671875, 13775049/1075000, 16080477/860000, 22480167/860000]

theorem initialSupport_minusQ_pos {u : ℝ} (hu : u ∈ Set.Icc (96/25 : ℝ) (9/2)) :
    0 < -initialSupportQ u := by
  have hid (t : ℝ) : (fun u => -initialSupportQ u)
      (((96/25 : ℚ) : ℝ) + (((9/2 : ℚ) : ℝ) - ((96/25 : ℚ) : ℝ))*t) =
      bernsteinExpansion 3 (fun i => (initialSupportQCoeffs i : ℝ)) t := by
    dsimp only [initialSupportClearedEnvelope, initialSupportGuard, initialSupportW,
      initialSupportB, initialSupportD, initialSupportError, initialSupportQ, gaussianFifthA]
    unfold initialSupportQCoeffs bernsteinExpansion bernsteinBasis
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num [Nat.choose]
    ring
  have hc (i : Fin 4) : (1 : ℚ) ≤ initialSupportQCoeffs i := by
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    norm_num [initialSupportQCoeffs]
  exact bernstein_pos_on_Icc_rat (f := (fun u => -initialSupportQ u))
    (a := 96/25) (b := 9/2) (m := 1)
    (by norm_num) hid (by norm_num) hc (by norm_num at hu ⊢; exact hu)

private def initialSupportWCoeffs : Fin 6 → ℚ := ![434794719/68359375, 176425791/25000000, 136509957/17500000, 12025329/1400000, 65949/7000, 10539/1024]

theorem initialSupportW_pos {u : ℝ} (hu : u ∈ Set.Icc (96/25 : ℝ) (9/2)) :
    0 < initialSupportW u := by
  have hid (t : ℝ) : (fun u => initialSupportW u)
      (((96/25 : ℚ) : ℝ) + (((9/2 : ℚ) : ℝ) - ((96/25 : ℚ) : ℝ))*t) =
      bernsteinExpansion 5 (fun i => (initialSupportWCoeffs i : ℝ)) t := by
    dsimp only [initialSupportClearedEnvelope, initialSupportGuard, initialSupportW,
      initialSupportB, initialSupportD, initialSupportError, initialSupportQ, gaussianFifthA]
    unfold initialSupportWCoeffs bernsteinExpansion bernsteinBasis
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num [Nat.choose]
    ring
  have hc (i : Fin 6) : (1 : ℚ) ≤ initialSupportWCoeffs i := by
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    norm_num [initialSupportWCoeffs]
  exact bernstein_pos_on_Icc_rat (f := (fun u => initialSupportW u))
    (a := 96/25) (b := 9/2) (m := 1)
    (by norm_num) hid (by norm_num) hc (by norm_num at hu ⊢; exact hu)

private def initialSupportGuardCoeffs : Fin 11 → ℚ := ![205630900820984117004437/17441894531250000000000, 639839204215274651011/49833984375000000000, 3893703543968865594313/279070312500000000000, 675503091879943561457/44651250000000000000, 409248990182384696479/25004700000000000000, 706798344638921693/40007520000000000, 152236211311262279/8001504000000000, 37387558863958469/1828915200000000, 3206204484323453/146313216000000, 1224585286237/52254720000, 47782281031/1911029760]

theorem initialSupportGuard_pos {u : ℝ} (hu : u ∈ Set.Icc (96/25 : ℝ) (9/2)) :
    0 < initialSupportGuard u := by
  have hid (t : ℝ) : (fun u => initialSupportGuard u)
      (((96/25 : ℚ) : ℝ) + (((9/2 : ℚ) : ℝ) - ((96/25 : ℚ) : ℝ))*t) =
      bernsteinExpansion 10 (fun i => (initialSupportGuardCoeffs i : ℝ)) t := by
    dsimp only [initialSupportClearedEnvelope, initialSupportGuard, initialSupportW,
      initialSupportB, initialSupportD, initialSupportError, initialSupportQ, gaussianFifthA]
    unfold initialSupportGuardCoeffs bernsteinExpansion bernsteinBasis
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num [Nat.choose]
    ring
  have hc (i : Fin 11) : (1 : ℚ) ≤ initialSupportGuardCoeffs i := by
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    norm_num [initialSupportGuardCoeffs]
  exact bernstein_pos_on_Icc_rat (f := (fun u => initialSupportGuard u))
    (a := 96/25) (b := 9/2) (m := 1)
    (by norm_num) hid (by norm_num) hc (by norm_num at hu ⊢; exact hu)

private def initialSupportMarginCoeffs : Fin 12 → ℚ := ![1004725205467263570061264456013597/1854370348155498504638671875000000, 3151547555564279813572186774298279/1186797022819519042968750000000000, 9739821560709001547790650833629473/1898875236511230468750000000000000, 12153150252891542647583062969768639/1519100189208984375000000000000000, 343553625803253223977749629472921/30382003784179687500000000000000, 1194420489025227338697878156273/79134521484375000000000000000, 21125782735194773645299274668903/1088891015625000000000000000000, 3021086882438763827000948323043/124444687500000000000000000000, 2315246095295208622535483981/77777929687500000000000000, 1788189510162976766803875377/49777875000000000000000000, 8521145555534435220294293/199111500000000000000000, 918190972197907757539439/18204480000000000000000]

theorem initialSupport_minusCleared_pos {u : ℝ} (hu : u ∈ Set.Icc (96/25 : ℝ) (9/2)) :
    0 < -initialSupportClearedEnvelope u := by
  have hid (t : ℝ) : (fun u => -initialSupportClearedEnvelope u)
      (((96/25 : ℚ) : ℝ) + (((9/2 : ℚ) : ℝ) - ((96/25 : ℚ) : ℝ))*t) =
      bernsteinExpansion 11 (fun i => (initialSupportMarginCoeffs i : ℝ)) t := by
    dsimp only [initialSupportClearedEnvelope, initialSupportGuard, initialSupportW,
      initialSupportB, initialSupportD, initialSupportError, initialSupportQ, gaussianFifthA]
    unfold initialSupportMarginCoeffs bernsteinExpansion bernsteinBasis
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num [Nat.choose]
    ring
  have hc (i : Fin 12) : (1/2 : ℚ) ≤ initialSupportMarginCoeffs i := by
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    norm_num [initialSupportMarginCoeffs]
  exact bernstein_pos_on_Icc_rat (f := (fun u => -initialSupportClearedEnvelope u))
    (a := 96/25) (b := 9/2) (m := 1/2)
    (by norm_num) hid (by norm_num) hc (by norm_num at hu ⊢; exact hu)

/-- Positive lower square root and upper support scale for every n >= 43. -/
theorem initialSupport_rounding :
    (0 : ℝ) < 162/25 ∧ (162/25 : ℝ)^2 ≤ 42 ∧
    (0 : ℝ) < 3162/3125 ∧ (43/42 : ℝ) < (3162/3125 : ℝ)^2 := by norm_num

theorem initialSupportQ_neg_on_interval {u : ℝ}
    (hu : u ∈ Set.Icc (96/25 : ℝ) (9/2)) : initialSupportQ u < 0 := by
  linarith only [initialSupport_minusQ_pos hu]

theorem initialSupport_guard {u : ℝ} (hu : u ∈ Set.Icc (96/25 : ℝ) (9/2)) :
    gaussianFifthA u/2+2*initialSupportB u+3*initialSupportD u ≤ initialSupportT u := by
  have hw := initialSupportW_pos hu
  have hg := initialSupportGuard_pos hu
  have hid : (initialSupportT u-(gaussianFifthA u/2+2*initialSupportB u+
      3*initialSupportD u))*initialSupportW u = initialSupportGuard u := by
    unfold initialSupportT initialSupportGuard
    field_simp [ne_of_gt hw]
    ring
  nlinarith only [hw,hg,hid]

theorem initialSupport_fifthEnvelope_neg {u : ℝ}
    (hu : u ∈ Set.Icc (96/25 : ℝ) (9/2)) : initialSupportFifthEnvelope u < 0 := by
  have hw := initialSupportW_pos hu
  have hg := initialSupport_minusCleared_pos hu
  have hid : initialSupportFifthEnvelope u*initialSupportW u =
      initialSupportClearedEnvelope u := by
    unfold initialSupportFifthEnvelope initialSupportClearedEnvelope initialSupportT
    field_simp [ne_of_gt hw]
    ring
  nlinarith only [hw,hg,hid]

/-- All translated coefficients are positive on the complete outer ray. -/
theorem initialSupportQ_neg_on_ray {u : ℝ} (hu : 9/2 ≤ u) : initialSupportQ u < 0 := by
  have hy : 0 ≤ u-9/2 := sub_nonneg.mpr hu
  have hid : -initialSupportQ u = 22480167/860000+
      1353/40*(u-9/2)+
      429/40*(u-9/2)^2+
      1*(u-9/2)^3 := by
    unfold initialSupportQ
    ring
  have hp : 0 < -initialSupportQ u := by rw [hid]; positivity
  linarith only [hp]

/-- All translated coefficients are positive on the complete outer ray. -/
theorem initialSupport_coarseEnvelope_neg {u : ℝ} (hu : 9/2 ≤ u) : initialSupportCoarseEnvelope u < 0 := by
  have hy : 0 ≤ u-9/2 := sub_nonneg.mpr hu
  have hid : -initialSupportCoarseEnvelope u = 5984256773/1720000000+
      768107/80000*(u-9/2)+
      279351/80000*(u-9/2)^2+
      2057/6000*(u-9/2)^3 := by
    unfold initialSupportCoarseEnvelope initialSupportQ
    ring
  have hp : 0 < -initialSupportCoarseEnvelope u := by rw [hid]; positivity
  linarith only [hp]

/-- The exact scalar certificate bounds the original Gaussian term for
every n >= 43 and every raw threshold, on both displacement signs. -/
theorem initialSupportGaussian_bound (n : ℕ) (hn : 43 ≤ n) (H t : ℝ)
    (ht : |t| ∈ Set.Icc (96/25 : ℝ) (9/2)) :
    predecessorGaussianTerm n H t ≤
      (3162/3125 : ℝ)^3*((2/5)*initialSupportT |t|+initialSupportError |t|) := by
  have hW : 0 < gaussianFifthA |t| - 15*gaussianFifthD ((43 : ℝ)-1) |t|/2 := by
    convert initialSupportW_pos ht using 1
    norm_num [initialSupportW, initialSupportD, gaussianFifthD]
  have hT : gaussianFifthA |t|/2 + 2*gaussianBandB (162/25) |t| +
      3*gaussianFifthD ((43 : ℝ)-1) |t| ≤
      gaussianBandTarget ((43 : ℝ)-1) (162/25) 0 |t| := by
    convert initialSupport_guard ht using 1 <;>
      norm_num [gaussianBandB, gaussianBandTarget, gaussianFrozenT, gaussianFifthD,
        initialSupportB, initialSupportD, initialSupportT, initialSupportW]
  have hg := predecessorGaussianTerm_le_unbounded_band 43 n (by omega) hn H t
    (162/25) (3162/3125) (by linarith [ht.1]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hW hT
  convert hg using 1
  norm_num [gaussianBandBound, gaussianBandTarget, gaussianFrozenT, gaussianBandB,
    gaussianBandError, gaussianFifthD, initialSupportT, initialSupportW,
    initialSupportD, initialSupportB, initialSupportError]

end BerryEsseen
