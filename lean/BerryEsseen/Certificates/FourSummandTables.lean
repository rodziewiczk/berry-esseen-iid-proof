module

public import BerryEsseen.Certificates.PrawitzQuadrature
public import BerryEsseen.Analysis.FourSummandReferenceCalculus

/-!
# Pre-Evaluated Universal Kernel, Phase, and Gaussian Tables (`j:finite:n4numerical`)

Pre-computes and certifies (via 16-node modular `prawitz_kernel_eq_rfl` chunks and complete
real/complex soundness theorems) the universal `N = 256` midpoint quadrature kernel,
phase-stepping, subinterval second-derivative integral, Hermite–Genocchi truncation, and
`229`-point `1 / 32`-grid Gaussian CDF tables used by the four-summand certificate checker
(`FourSummandChecker.lean`).
-/

@[expose] public section

namespace BerryEsseen

/-! ## 0. First-Order `Bool.cond` Guard Extractor (Zero `.match_1`, Zero `kabstract`) -/

/-- Extracts `c = true` and `t = some y` from `cond c t none = some y` by first-order matching. -/
theorem guard_cond_eq_some {β : Type} {c : Bool} {t : Option β} {y : β}
    (h : cond c t none = some y) :
    c = true ∧ t = some y := by
  cases c with
  | false => cases h
  | true => exact ⟨rfl, h⟩

/-! ## 1. Absolute Upper Endpoint `DInterval.absHi` and Complex Intervals `CInterval` -/

/-- Outward upper bound `max (-x.lo) x.hi` on `|u|` for `u ∈ [x.lo, x.hi]`. -/
@[inline] def DInterval.absHi (x : DInterval) : SInt :=
  SInt.max (SInt.negate x.lo) x.hi

theorem DInterval.abs_le_absHi {x : DInterval} {u : ℝ} (hx : x.mem u) :
    |u| ≤ (DInterval.absHi x).toReal := by
  unfold DInterval.absHi
  rw [SInt.toReal_max, SInt.toReal_negate]
  refine abs_le.mpr ⟨?_, hx.2.trans (le_max_right _ _)⟩
  have h1 : -x.lo.toReal ≤ max (-x.lo.toReal) x.hi.toReal := le_max_left _ _
  linarith [hx.1]

/-- Outward rectangular complex interval `re + i * im`. -/
structure CInterval where
  re : DInterval
  im : DInterval
deriving Repr, DecidableEq

/-- Continuation combinator on `CInterval`. -/
@[inline] def CInterval.letForce {α : Type} (z : CInterval) (k : CInterval → α) : α := k z

@[simp] theorem CInterval.letForce_eq {α : Type} (z : CInterval) (k : CInterval → α) :
    z.letForce k = k z := rfl

/-- Complex interval membership `I.re.mem z.re ∧ I.im.mem z.im`. -/
def CInterval.mem (I : CInterval) (z : ℂ) : Prop :=
  I.re.mem z.re ∧ I.im.mem z.im

@[inline] def CInterval.zero : CInterval :=
  ⟨DInterval.zero, DInterval.zero⟩

@[inline] def CInterval.ofRealDI (x : DInterval) : CInterval :=
  ⟨x, DInterval.zero⟩

@[inline] def CInterval.add (a b : CInterval) : CInterval :=
  ⟨DInterval.add a.re b.re, DInterval.add a.im b.im⟩

@[inline] def CInterval.sub (a b : CInterval) : CInterval :=
  ⟨DInterval.sub a.re b.re, DInterval.sub a.im b.im⟩

def CInterval.mul (a b : CInterval) : CInterval :=
  ⟨DInterval.sub (DInterval.mul a.re b.re) (DInterval.mul a.im b.im),
   DInterval.add (DInterval.mul a.re b.im) (DInterval.mul a.im b.re)⟩

def CInterval.sq (a : CInterval) : CInterval :=
  ⟨DInterval.sub (DInterval.sq a.re) (DInterval.sq a.im),
   DInterval.mulNat 2 (DInterval.mul a.re a.im)⟩

@[inline] def CInterval.scale (s : DInterval) (z : CInterval) : CInterval :=
  ⟨DInterval.mul s z.re, DInterval.mul s z.im⟩

/-- Checked outward upper bound on `‖z‖ = √(z.re^2 + z.im^2)` via `Option.bind`. -/
def CInterval.normHi (z : CInterval) : Option SInt :=
  let s := DInterval.add (DInterval.sq z.re) (DInterval.sq z.im)
  Option.bind (DInterval.sqrtChecked ⟨SInt.zero, SInt.maxZero s.hi⟩) fun y => some y.hi

/-- Checked outward enclosure of `Complex.exp (Complex.I * φ)` for `|φ| ≤ 14` via half-angle. -/
def CInterval.expImagChecked (theta : DInterval) : Option CInterval :=
  cond (SInt.ble SInt.zero theta.lo)
    (Option.bind (DInterval.sinCosChecked (DInterval.divNat theta 2)) fun sc =>
      let c2 := DInterval.clampUnit (DInterval.sub (DInterval.sq sc.2) (DInterval.sq sc.1))
      let s2 := DInterval.clampUnit (DInterval.mulNat 2 (DInterval.mul sc.1 sc.2))
      some ⟨c2, s2⟩)
    (cond (SInt.ble theta.hi SInt.zero)
      (Option.bind (DInterval.sinCosChecked (DInterval.divNat (DInterval.neg theta) 2)) fun sc =>
        let c2 := DInterval.clampUnit (DInterval.sub (DInterval.sq sc.2) (DInterval.sq sc.1))
        let s2 := DInterval.neg (DInterval.clampUnit (DInterval.mulNat 2 (DInterval.mul sc.1 sc.2)))
        some ⟨c2, s2⟩)
      (Option.bind (DInterval.sinCosChecked (DInterval.divNat ⟨SInt.zero, DInterval.absHi theta⟩ 2)) fun sc =>
        let c2 := DInterval.clampUnit (DInterval.sub (DInterval.sq sc.2) (DInterval.sq sc.1))
        let sAbs := DInterval.absHi (DInterval.clampUnit (DInterval.mulNat 2 (DInterval.mul sc.1 sc.2)))
        some ⟨c2, ⟨SInt.negate sAbs, sAbs⟩⟩))

theorem CInterval.mem_zero : CInterval.zero.mem 0 := by
  unfold CInterval.zero CInterval.mem
  exact ⟨by simpa using DInterval.mem_zero, by simpa using DInterval.mem_zero⟩

theorem CInterval.mem_ofRealDI {x : DInterval} {r : ℝ} (hx : x.mem r) :
    (CInterval.ofRealDI x).mem (r : ℂ) := by
  unfold CInterval.ofRealDI CInterval.mem
  exact ⟨by simpa using hx, by simpa using DInterval.mem_zero⟩

theorem CInterval.mem_add {a b : CInterval} {z w : ℂ} (ha : a.mem z) (hb : b.mem w) :
    (CInterval.add a b).mem (z + w) := by
  unfold CInterval.add CInterval.mem
  exact ⟨by simpa [Complex.add_re] using DInterval.mem_add ha.1 hb.1,
         by simpa [Complex.add_im] using DInterval.mem_add ha.2 hb.2⟩

theorem CInterval.mem_sub {a b : CInterval} {z w : ℂ} (ha : a.mem z) (hb : b.mem w) :
    (CInterval.sub a b).mem (z - w) := by
  unfold CInterval.sub CInterval.mem
  exact ⟨by simpa [Complex.sub_re] using DInterval.mem_sub ha.1 hb.1,
         by simpa [Complex.sub_im] using DInterval.mem_sub ha.2 hb.2⟩

theorem CInterval.mem_mul {a b : CInterval} {z w : ℂ} (ha : a.mem z) (hb : b.mem w) :
    (CInterval.mul a b).mem (z * w) := by
  unfold CInterval.mul CInterval.mem
  exact ⟨by simpa [Complex.mul_re] using
              DInterval.mem_sub (DInterval.mem_mul ha.1 hb.1) (DInterval.mem_mul ha.2 hb.2),
         by simpa [Complex.mul_im] using
              DInterval.mem_add (DInterval.mem_mul ha.1 hb.2) (DInterval.mem_mul ha.2 hb.1)⟩

theorem CInterval.mem_sq {a : CInterval} {z : ℂ} (ha : a.mem z) :
    (CInterval.sq a).mem (z ^ 2) := by
  unfold CInterval.sq CInterval.mem
  refine ⟨?_, ?_⟩
  · have hre : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
      rw [pow_two, Complex.mul_re]; ring
    rw [hre]
    exact DInterval.mem_sub (DInterval.mem_sq ha.1) (DInterval.mem_sq ha.2)
  · have him : (z ^ 2).im = ((2 : ℕ) : ℝ) * (z.re * z.im) := by
      rw [pow_two, Complex.mul_im]; push_cast; ring
    rw [him]
    exact DInterval.mem_mulNat 2 (DInterval.mem_mul ha.1 ha.2)

theorem CInterval.mem_scale {s : DInterval} {zI : CInterval} {r : ℝ} {z : ℂ}
    (hs : s.mem r) (hz : zI.mem z) :
    (CInterval.scale s zI).mem ((r : ℂ) * z) := by
  unfold CInterval.scale CInterval.mem
  exact ⟨by simpa using DInterval.mem_mul hs hz.1,
         by simpa using DInterval.mem_mul hs hz.2⟩

theorem CInterval.norm_le_normHi {I : CInterval} {h : SInt} {z : ℂ}
    (hn : CInterval.normHi I = some h) (hz : I.mem z) :
    ‖z‖ ≤ h.toReal := by
  unfold CInterval.normHi at hn
  obtain ⟨y, hsq, hy_eq⟩ := Option.bind_eq_some_iff.mp hn
  injection hy_eq with h_eq
  subst h_eq
  have hs_mem : (DInterval.add (DInterval.sq I.re) (DInterval.sq I.im)).mem (z.re ^ 2 + z.im ^ 2) :=
    DInterval.mem_add (DInterval.mem_sq hz.1) (DInterval.mem_sq hz.2)
  have hnn : 0 ≤ z.re ^ 2 + z.im ^ 2 := by positivity
  have hhi : z.re ^ 2 + z.im ^ 2 ≤
      (SInt.maxZero (DInterval.add (DInterval.sq I.re) (DInterval.sq I.im)).hi).toReal := by
    rw [SInt.toReal_maxZero]; exact hs_mem.2.trans (le_max_right 0 _)
  have hbox : (⟨SInt.zero,
      SInt.maxZero (DInterval.add (DInterval.sq I.re) (DInterval.sq I.im)).hi⟩ : DInterval).mem
      (z.re ^ 2 + z.im ^ 2) :=
    ⟨by simp [SInt.toReal_zero, hnn], hhi⟩
  have hy := DInterval.mem_sqrtChecked hsq hbox
  have hnorm_eq : ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
    have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← hnsq, Real.sqrt_sq (norm_nonneg z)]
  rw [hnorm_eq]
  exact hy.2

theorem CInterval.mem_expImagChecked {theta : DInterval} {zI : CInterval} {φ : ℝ}
    (hexp : CInterval.expImagChecked theta = some zI) (hφ : theta.mem φ) :
    zI.mem (Complex.exp (Complex.I * (φ : ℂ))) := by
  have hre_eq : (Complex.exp (Complex.I * (φ : ℂ))).re = Real.cos φ := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have him_eq : (Complex.exp (Complex.I * (φ : ℂ))).im = Real.sin φ := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  unfold CInterval.expImagChecked at hexp
  cases hlo : SInt.ble SInt.zero theta.lo with
  | true =>
    rw [hlo] at hexp
    obtain ⟨⟨su, cu⟩, hsc, hz_eq⟩ := Option.bind_eq_some_iff.mp hexp
    injection hz_eq with hz_eq'
    subst hz_eq'
    have hu_mem : (DInterval.divNat theta 2).mem (φ / 2) := by
      simpa using DInterval.mem_divNat hφ (by decide : 1 ≤ 2)
    obtain ⟨hsu, hcu⟩ := DInterval.mem_sinCosChecked hsc hu_mem
    have hc2_raw : (DInterval.sub (DInterval.sq cu) (DInterval.sq su)).mem (Real.cos φ) := by
      have hdbl : Real.cos φ = Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 := by
        have : φ = 2 * (φ / 2) := by ring
        conv_lhs => rw [this]
        exact Real.cos_two_mul' (φ / 2)
      rw [hdbl]
      exact DInterval.mem_sub (DInterval.mem_sq hcu) (DInterval.mem_sq hsu)
    have hs2_raw : (DInterval.mulNat 2 (DInterval.mul su cu)).mem (Real.sin φ) := by
      have hdbl : Real.sin φ = (2 : ℕ) * (Real.sin (φ / 2) * Real.cos (φ / 2)) := by
        have : φ = 2 * (φ / 2) := by ring
        conv_lhs => rw [this]
        rw [Real.sin_two_mul]; push_cast; ring
      rw [hdbl]
      exact DInterval.mem_mulNat 2 (DInterval.mem_mul hsu hcu)
    exact ⟨by rw [hre_eq]; exact DInterval.mem_clampUnit hc2_raw (Real.neg_one_le_cos φ) (Real.cos_le_one φ),
           by rw [him_eq]; exact DInterval.mem_clampUnit hs2_raw (Real.neg_one_le_sin φ) (Real.sin_le_one φ)⟩
  | false =>
    rw [hlo] at hexp
    cases hhi : SInt.ble theta.hi SInt.zero with
    | true =>
      rw [hhi] at hexp
      obtain ⟨⟨su, cu⟩, hsc, hz_eq⟩ := Option.bind_eq_some_iff.mp hexp
      injection hz_eq with hz_eq'
      subst hz_eq'
      have hu_mem : (DInterval.divNat (DInterval.neg theta) 2).mem ((-φ) / 2) := by
        simpa using DInterval.mem_divNat (DInterval.mem_neg hφ) (by decide : 1 ≤ 2)
      obtain ⟨hsu, hcu⟩ := DInterval.mem_sinCosChecked hsc hu_mem
      have hc2_raw : (DInterval.sub (DInterval.sq cu) (DInterval.sq su)).mem (Real.cos φ) := by
        have hdbl : Real.cos φ = Real.cos ((-φ) / 2) ^ 2 - Real.sin ((-φ) / 2) ^ 2 := by
          rw [← Real.cos_neg φ]
          have : -φ = 2 * ((-φ) / 2) := by ring
          conv_lhs => rw [this]
          exact Real.cos_two_mul' ((-φ) / 2)
        rw [hdbl]
        exact DInterval.mem_sub (DInterval.mem_sq hcu) (DInterval.mem_sq hsu)
      have hs2_pos : (DInterval.mulNat 2 (DInterval.mul su cu)).mem (Real.sin (-φ)) := by
        have hdbl : Real.sin (-φ) = (2 : ℕ) * (Real.sin ((-φ) / 2) * Real.cos ((-φ) / 2)) := by
          have : -φ = 2 * ((-φ) / 2) := by ring
          conv_lhs => rw [this]
          rw [Real.sin_two_mul]; push_cast; ring
        rw [hdbl]
        exact DInterval.mem_mulNat 2 (DInterval.mem_mul hsu hcu)
      have hs2_cl := DInterval.mem_clampUnit hs2_pos (Real.neg_one_le_sin (-φ)) (Real.sin_le_one (-φ))
      have hs_neg : Real.sin φ = -Real.sin (-φ) := by rw [Real.sin_neg, neg_neg]
      exact ⟨by rw [hre_eq]; exact DInterval.mem_clampUnit hc2_raw (Real.neg_one_le_cos φ) (Real.cos_le_one φ),
             by rw [him_eq, hs_neg]; exact DInterval.mem_neg hs2_cl⟩
    | false =>
      rw [hhi] at hexp
      obtain ⟨⟨su, cu⟩, hsc, hz_eq⟩ := Option.bind_eq_some_iff.mp hexp
      injection hz_eq with hz_eq'
      subst hz_eq'
      have habs_mem : (⟨SInt.zero, DInterval.absHi theta⟩ : DInterval).mem |φ| :=
        ⟨by simp [SInt.toReal_zero], DInterval.abs_le_absHi hφ⟩
      have hu_mem : (DInterval.divNat ⟨SInt.zero, DInterval.absHi theta⟩ 2).mem (|φ| / 2) := by
        simpa using DInterval.mem_divNat habs_mem (by decide : 1 ≤ 2)
      obtain ⟨hsu, hcu⟩ := DInterval.mem_sinCosChecked hsc hu_mem
      have hc2_raw : (DInterval.sub (DInterval.sq cu) (DInterval.sq su)).mem (Real.cos φ) := by
        have hdbl : Real.cos φ = Real.cos (|φ| / 2) ^ 2 - Real.sin (|φ| / 2) ^ 2 := by
          rw [← Real.cos_abs φ]
          have : |φ| = 2 * (|φ| / 2) := by ring
          conv_lhs => rw [this]
          exact Real.cos_two_mul' (|φ| / 2)
        rw [hdbl]
        exact DInterval.mem_sub (DInterval.mem_sq hcu) (DInterval.mem_sq hsu)
      have hs_abs_mem : (DInterval.clampUnit (DInterval.mulNat 2 (DInterval.mul su cu))).mem (Real.sin (|φ|)) := by
        refine DInterval.mem_clampUnit ?_ (Real.neg_one_le_sin (|φ|)) (Real.sin_le_one (|φ|))
        have hdbl : Real.sin (|φ|) = (2 : ℕ) * (Real.sin (|φ| / 2) * Real.cos (|φ| / 2)) := by
          have : |φ| = 2 * (|φ| / 2) := by ring
          conv_lhs => rw [this]
          rw [Real.sin_two_mul]; push_cast; ring
        rw [hdbl]
        exact DInterval.mem_mulNat 2 (DInterval.mem_mul hsu hcu)
      have habs_sin : |Real.sin φ| = |Real.sin (|φ|)| := by
        rcases le_total 0 φ with h0 | h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_nonpos h0, Real.sin_neg, abs_neg]
      have hs_le : |Real.sin φ| ≤ (DInterval.absHi (DInterval.clampUnit (DInterval.mulNat 2 (DInterval.mul su cu)))).toReal := by
        rw [habs_sin]
        exact DInterval.abs_le_absHi hs_abs_mem
      obtain ⟨hsl, hsr⟩ := abs_le.mp hs_le
      refine ⟨by rw [hre_eq]; exact DInterval.mem_clampUnit hc2_raw (Real.neg_one_le_cos φ) (Real.cos_le_one φ), ?_⟩
      rw [him_eq]
      exact ⟨by rwa [SInt.toReal_negate], hsr⟩

/-! ## 2. Pure-`Nat` / `DInterval` `2 Φ(x_r)` Fine-Grid Table (`r = 0..228`) -/

/-- Iterative loop accumulating `∑_{j=k}^{k+rem-1} (-1)^j z^(2j+1) / (2^j j! (2j+1))`
using pure `Nat.add` / `Nat.mul` / `Nat.mod` and `Bool.cond` primitives. -/
def gaussHalfIntLoopAux (z2 : DInterval) :
    Nat → Nat → DInterval → Nat → DInterval → DInterval
  | 0, _, _, _, acc => acc
  | rem' + 1, j, zOdd, factPow2, acc =>
    let denom := Nat.mul factPow2 (Nat.add (Nat.mul 2 j) 1)
    let term := DInterval.divNat zOdd denom
    let sTerm := cond (Nat.beq (Nat.mod j 2) 0) term (DInterval.neg term)
    let acc' := DInterval.add acc sTerm
    cond (Nat.beq rem' 0) acc'
      (let zOdd' := DInterval.mul zOdd z2
       let j1 := Nat.add j 1
       gaussHalfIntLoopAux z2 rem' j1 zOdd' (Nat.mul factPow2 (Nat.mul 2 j1)) acc')

/-- Bracket combiner for `gaussTwoPhiFineCheckedAux` taking pre-computed `evenS` and `oddS`. -/
def gaussTwoPhiCombine (isPos : Bool) (evenS oddS : DInterval) : DInterval :=
  let evenClamped : DInterval := ⟨SInt.maxZero evenS.lo, SInt.maxZero evenS.hi⟩
  let phi0Lo := DInterval.ofURat ⟨398942280401, 1000000000000⟩
  let phi0Hi := DInterval.ofURat ⟨398942280402, 1000000000000⟩
  let tLo := DInterval.mulNat 2 (DInterval.mul phi0Lo evenClamped)
  let tHi := DInterval.mulNat 2 (DInterval.mul phi0Hi oddS)
  let one := DInterval.ofNat 1
  cond isPos
    ⟨(DInterval.add one tLo).lo, (DInterval.add one tHi).hi⟩
    ⟨(DInterval.sub one tHi).lo, (DInterval.sub one tLo).hi⟩

/--Evaluates `2 Φ` from an explicit sign flag `isPos` and unsigned numerator `num`. -/
def gaussTwoPhiFromFlag (isPos : Bool) (num mHalf : Nat) : DInterval :=
  let zI := DInterval.ofURat ⟨num, 64⟩
  let z2 := DInterval.sq zI
  let twoM := Nat.mul 2 mHalf
  gaussTwoPhiCombine isPos
    (gaussHalfIntLoopAux z2 twoM 0 zI 1 DInterval.zero)
    (gaussHalfIntLoopAux z2 (Nat.add twoM 1) 0 zI 1 DInterval.zero)

/-- Symbolic-order helper for `gaussTwoPhiFineChecked` (`mHalf = 16` at call site). -/
def gaussTwoPhiFineCheckedAux (mHalf r : Nat) : DInterval :=
  cond (Nat.ble 128 r)
    (gaussTwoPhiFromFlag true (Nat.sub r 128) mHalf)
    (gaussTwoPhiFromFlag false (Nat.sub 128 r) mHalf)

/-- Outward `DInterval` enclosure of `2 * gaussianCDF ((-4 + r / 32) / 2)` for `r : Nat`. -/
@[inline] def gaussTwoPhiFineChecked (r : Nat) : DInterval :=
  gaussTwoPhiFineCheckedAux 16 r

def buildListRangeAux {α : Type} (f : Nat → α) : Nat → Nat → List α
  | 0, _ => []
  | rem + 1, idx => f idx :: buildListRangeAux f rem (Nat.add idx 1)

def computeN4TwoPhiFineList : List DInterval :=
  buildListRangeAux gaussTwoPhiFineChecked 229 0

private theorem gaussHalfIntLoopAux_mem {z2 : DInterval} {z : ℝ} (hz2 : z2.mem (z ^ 2))
    (rem j : Nat) {zOdd : DInterval} {factPow2 : Nat} {acc : DInterval} {accVal : ℝ}
    (hzOdd : zOdd.mem (z ^ (2 * j + 1)))
    (hfp : factPow2 = 2 ^ j * j.factorial)
    (hacc : acc.mem accVal) :
    (gaussHalfIntLoopAux z2 rem j zOdd factPow2 acc).mem
      (accVal + ∑ k ∈ Finset.Ico j (j + rem),
        (-1 : ℝ) ^ k * z ^ (2 * k + 1) /
          ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) * (2 * k + 1 : ℝ))) := by
  induction rem generalizing j zOdd factPow2 acc accVal with
  | zero =>
    simpa [gaussHalfIntLoopAux] using hacc
  | succ rem' ih =>
    unfold gaussHalfIntLoopAux
    let denom := factPow2 * (2 * j + 1)
    have hfp_pos : 1 ≤ factPow2 := by
      rw [hfp]; exact Nat.mul_pos (Nat.two_pow_pos j) (Nat.factorial_pos j)
    have hden_pos : 1 ≤ denom := by
      dsimp [denom]; nlinarith
    have hden_cast : (denom : ℝ) = (2 : ℝ) ^ j * (Nat.factorial j : ℝ) * (2 * (j : ℝ) + 1) := by
      dsimp [denom]; rw [hfp]; push_cast; ring
    have hterm_mem : (DInterval.divNat zOdd (Nat.mul factPow2 (Nat.add (Nat.mul 2 j) 1))).mem
        (z ^ (2 * j + 1) / ((2 : ℝ) ^ j * (Nat.factorial j : ℝ) * (2 * (j : ℝ) + 1))) := by
      rw [← hden_cast]
      exact DInterval.mem_divNat hzOdd hden_pos
    let termVal : ℝ := (-1 : ℝ) ^ j * z ^ (2 * j + 1) /
      ((2 : ℝ) ^ j * (Nat.factorial j : ℝ) * (2 * (j : ℝ) + 1))
    have hsTerm_mem : (cond (Nat.beq (Nat.mod j 2) 0)
        (DInterval.divNat zOdd (Nat.mul factPow2 (Nat.add (Nat.mul 2 j) 1)))
        (DInterval.neg (DInterval.divNat zOdd (Nat.mul factPow2 (Nat.add (Nat.mul 2 j) 1))))).mem
        termVal := by
      by_cases hm : j % 2 = 0
      · have hb : Nat.beq (Nat.mod j 2) 0 = true := Nat.beq_eq.mpr hm
        rw [hb]
        have hp1 : (-1 : ℝ) ^ j = 1 := Even.neg_one_pow ⟨j / 2, by omega⟩
        dsimp [termVal]; rw [hp1, one_mul]; exact hterm_mem
      · have hb : Nat.beq (Nat.mod j 2) 0 = false := beq_false_of_ne hm
        rw [hb]
        have hp1 : (-1 : ℝ) ^ j = -1 := Odd.neg_one_pow ⟨j / 2, by omega⟩
        have hneg_eq : termVal = -(z ^ (2 * j + 1) /
            ((2 : ℝ) ^ j * (Nat.factorial j : ℝ) * (2 * (j : ℝ) + 1))) := by
          dsimp [termVal]; rw [hp1]; ring
        rw [hneg_eq]
        exact DInterval.mem_neg hterm_mem
    have hacc' := DInterval.mem_add hacc hsTerm_mem
    cases rem' with
    | zero =>
      have hico1 : Finset.Ico j (j + 1) = {j} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hico1, Finset.sum_singleton]
      exact hacc'
    | succ rem'' =>
      let rem' := rem'' + 1
      have hp_eq : z ^ (2 * j + 1) * z ^ 2 = z ^ (2 * (j + 1) + 1) := by ring
      have hzOdd' : (DInterval.mul zOdd z2).mem (z ^ (2 * (j + 1) + 1)) := by
        rw [← hp_eq]
        exact DInterval.mem_mul hzOdd hz2
      have hfp' : Nat.mul factPow2 (Nat.mul 2 (Nat.add j 1)) = 2 ^ (j + 1) * (j + 1).factorial := by
        change factPow2 * (2 * (j + 1)) = 2 ^ (j + 1) * (j + 1).factorial
        rw [hfp, pow_succ, Nat.factorial_succ]; ring
      have hrec := ih (Nat.add j 1) hzOdd' hfp' hacc'
      have hico_split :
          (∑ k ∈ Finset.Ico j (j + (rem' + 1)),
            (-1 : ℝ) ^ k * z ^ (2 * k + 1) /
              ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) * (2 * (k : ℝ) + 1))) =
          termVal +
            (∑ k ∈ Finset.Ico (j + 1) (j + 1 + rem'),
              (-1 : ℝ) ^ k * z ^ (2 * k + 1) /
                ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) * (2 * (k : ℝ) + 1))) := by
        have hlen1 : j + (rem' + 1) = (j + 1) + rem' := by omega
        rw [hlen1, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
        rw [show (j + 1 + rem') - j = rem' + 1 by omega,
            show (j + 1 + rem') - (j + 1) = rem' by omega,
            Finset.sum_range_succ', add_zero]
        have hs_eq :
            (∑ k ∈ Finset.range rem',
              (-1 : ℝ) ^ (j + (k + 1)) * z ^ (2 * (j + (k + 1)) + 1) /
                ((2 : ℝ) ^ (j + (k + 1)) * (Nat.factorial (j + (k + 1)) : ℝ) *
                  (2 * ((j + (k + 1) : ℕ) : ℝ) + 1))) =
            (∑ x ∈ Finset.range rem',
              (-1 : ℝ) ^ (j + 1 + x) * z ^ (2 * (j + 1 + x) + 1) /
                ((2 : ℝ) ^ (j + 1 + x) * (Nat.factorial (j + 1 + x) : ℝ) *
                  (2 * ((j + 1 + x : ℕ) : ℝ) + 1))) :=
          Finset.sum_congr rfl fun k _ => by
            have : j + (k + 1) = j + 1 + k := by omega
            rw [this]
        rw [hs_eq]
        dsimp [termVal]; ring
      rw [hico_split, ← add_assoc]
      exact hrec

private theorem gaussTwoPhiCombine_pos {evenS oddS : DInterval} {evQ odQ : ℚ} {y : ℝ}
    (heven : evenS.mem (evQ : ℝ))
    (hodd : oddS.mem (odQ : ℝ))
    (hlo_cdf : ((1 / 2 + phi0RatLo * max 0 evQ : ℚ) : ℝ) ≤ y)
    (hhi_cdf : y ≤ ((1 / 2 + phi0RatHi * odQ : ℚ) : ℝ)) :
    (gaussTwoPhiCombine true evenS oddS).mem (2 * y) := by
  unfold gaussTwoPhiCombine
  have hp0_lo : (DInterval.ofURat ⟨398942280401, 1000000000000⟩).mem (phi0RatLo : ℝ) := by
    have heq : (phi0RatLo : ℝ) = (⟨398942280401, 1000000000000⟩ : URat).toReal := by
      unfold phi0RatLo URat.toReal; norm_num
    rw [heq]; exact DInterval.mem_ofURat rfl
  have hp0_hi : (DInterval.ofURat ⟨398942280402, 1000000000000⟩).mem (phi0RatHi : ℝ) := by
    have heq : (phi0RatHi : ℝ) = (⟨398942280402, 1000000000000⟩ : URat).toReal := by
      unfold phi0RatHi URat.toReal; norm_num
    rw [heq]; exact DInterval.mem_ofURat rfl
  have heven_clamp : (⟨SInt.maxZero evenS.lo, SInt.maxZero evenS.hi⟩ : DInterval).mem
      ((max 0 evQ : ℚ) : ℝ) := by
    push_cast
    unfold DInterval.mem
    rw [SInt.toReal_maxZero, SInt.toReal_maxZero]
    exact ⟨max_le_max le_rfl heven.1, max_le_max le_rfl heven.2⟩
  have htLo := DInterval.mem_mulNat 2 (DInterval.mem_mul hp0_lo heven_clamp)
  have htHi := DInterval.mem_mulNat 2 (DInterval.mem_mul hp0_hi hodd)
  have hone : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have h1 := (DInterval.mem_add hone htLo).1
  have h2 := (DInterval.mem_add hone htHi).2
  push_cast at hlo_cdf hhi_cdf h1 h2
  exact ⟨h1.trans (by linarith), (by linarith : 2 * y ≤ _).trans h2⟩

private theorem gaussTwoPhiCombine_neg {evenS oddS : DInterval} {evQ odQ : ℚ} {y : ℝ}
    (heven : evenS.mem (evQ : ℝ))
    (hodd : oddS.mem (odQ : ℝ))
    (hlo_cdf : ((1 / 2 - phi0RatHi * odQ : ℚ) : ℝ) ≤ y)
    (hhi_cdf : y ≤ ((1 / 2 - phi0RatLo * max 0 evQ : ℚ) : ℝ)) :
    (gaussTwoPhiCombine false evenS oddS).mem (2 * y) := by
  unfold gaussTwoPhiCombine
  have hp0_lo : (DInterval.ofURat ⟨398942280401, 1000000000000⟩).mem (phi0RatLo : ℝ) := by
    have heq : (phi0RatLo : ℝ) = (⟨398942280401, 1000000000000⟩ : URat).toReal := by
      unfold phi0RatLo URat.toReal; norm_num
    rw [heq]; exact DInterval.mem_ofURat rfl
  have hp0_hi : (DInterval.ofURat ⟨398942280402, 1000000000000⟩).mem (phi0RatHi : ℝ) := by
    have heq : (phi0RatHi : ℝ) = (⟨398942280402, 1000000000000⟩ : URat).toReal := by
      unfold phi0RatHi URat.toReal; norm_num
    rw [heq]; exact DInterval.mem_ofURat rfl
  have heven_clamp : (⟨SInt.maxZero evenS.lo, SInt.maxZero evenS.hi⟩ : DInterval).mem
      ((max 0 evQ : ℚ) : ℝ) := by
    push_cast
    unfold DInterval.mem
    rw [SInt.toReal_maxZero, SInt.toReal_maxZero]
    exact ⟨max_le_max le_rfl heven.1, max_le_max le_rfl heven.2⟩
  have htLo := DInterval.mem_mulNat 2 (DInterval.mem_mul hp0_lo heven_clamp)
  have htHi := DInterval.mem_mulNat 2 (DInterval.mem_mul hp0_hi hodd)
  have hone : (DInterval.ofNat 1).mem (1 : ℝ) := by simpa using DInterval.mem_ofNat 1
  have h1 := (DInterval.mem_sub hone htHi).1
  have h2 := (DInterval.mem_sub hone htLo).2
  push_cast at hlo_cdf hhi_cdf h1 h2
  exact ⟨h1.trans (by linarith), (by linarith : 2 * y ≤ _).trans h2⟩

private theorem gaussHalfIntLoopAux_zero_mem_rat {zI : DInterval} {zq : ℚ}
    (hzI : zI.mem (zq : ℝ)) (m : Nat) :
    (gaussHalfIntLoopAux (DInterval.sq zI) m 0 zI 1 DInterval.zero).mem
      (gaussHalfIntRat m zq : ℝ) := by
  rw [gaussHalfIntRat_coe]
  unfold gaussHalfIntPoly
  have hzOdd0 : zI.mem ((zq : ℝ) ^ (2 * 0 + 1)) := by simpa using hzI
  have h := gaussHalfIntLoopAux_mem (DInterval.mem_sq hzI) m 0 hzOdd0 (factPow2 := 1) (accVal := 0)
    (by norm_num) DInterval.mem_zero
  rw [zero_add, Nat.zero_add, ← Finset.range_eq_Ico] at h
  exact h

private theorem gaussTwoPhiFineCheckedAux_mem (mHalf r : Nat) :
    (gaussTwoPhiFineCheckedAux mHalf r).mem (2 * gaussianCDF ((-4 + (r : ℝ) / 32) / 2)) := by
  unfold gaussTwoPhiFineCheckedAux
  cases hr128 : Nat.ble 128 r with
  | true =>
    dsimp only [cond]
    unfold gaussTwoPhiFromFlag
    have hzI_mem : (DInterval.ofURat ⟨Nat.sub r 128, 64⟩).mem
        ((((Nat.sub r 128 : Nat) : ℚ) / 64 : ℚ) : ℝ) := by
      have heq : ((((Nat.sub r 128 : Nat) : ℚ) / 64 : ℚ) : ℝ) =
          (⟨Nat.sub r 128, 64⟩ : URat).toReal := by
        unfold URat.toReal; push_cast; rfl
      rw [heq]; exact DInterval.mem_ofURat rfl
    have heven_mem := gaussHalfIntLoopAux_zero_mem_rat hzI_mem (Nat.mul 2 mHalf)
    have hodd_mem := gaussHalfIntLoopAux_zero_mem_rat hzI_mem (Nat.add (Nat.mul 2 mHalf) 1)
    have hr_ge : 128 ≤ r := Nat.le_of_ble_eq_true hr128
    have hzq_nn : (0 : ℚ) ≤ ((Nat.sub r 128 : Nat) : ℚ) / 64 := by positivity
    have harg_eq : (-4 + (r : ℝ) / 32) / 2 = ((((Nat.sub r 128 : Nat) : ℚ) / 64 : ℚ) : ℝ) := by
      simp only [Nat.sub_eq]
      rw [Nat.cast_sub hr_ge]; push_cast; ring
    rw [harg_eq]
    have hcdf_lo := gaussianCDFRatLower_le mHalf (((Nat.sub r 128 : Nat) : ℚ) / 64)
    have hcdf_hi := le_gaussianCDFRatUpper mHalf (((Nat.sub r 128 : Nat) : ℚ) / 64)
    rw [gaussianCDFRatLower, ite_eq_left_iff.mpr fun h => absurd hzq_nn h] at hcdf_lo
    rw [gaussianCDFRatUpper, ite_eq_left_iff.mpr fun h => absurd hzq_nn h] at hcdf_hi
    exact gaussTwoPhiCombine_pos heven_mem hodd_mem hcdf_lo hcdf_hi
  | false =>
    dsimp only [cond]
    unfold gaussTwoPhiFromFlag
    have hzI_mem : (DInterval.ofURat ⟨Nat.sub 128 r, 64⟩).mem
        ((((Nat.sub 128 r : Nat) : ℚ) / 64 : ℚ) : ℝ) := by
      have heq : ((((Nat.sub 128 r : Nat) : ℚ) / 64 : ℚ) : ℝ) =
          (⟨Nat.sub 128 r, 64⟩ : URat).toReal := by
        unfold URat.toReal; push_cast; rfl
      rw [heq]; exact DInterval.mem_ofURat rfl
    have heven_mem := gaussHalfIntLoopAux_zero_mem_rat hzI_mem (Nat.mul 2 mHalf)
    have hodd_mem := gaussHalfIntLoopAux_zero_mem_rat hzI_mem (Nat.add (Nat.mul 2 mHalf) 1)
    have hr_lt : r < 128 := Nat.lt_of_not_le fun h => by
      rw [Nat.ble_eq_true_of_le h] at hr128; cases hr128
    have hnum_pos : (0 : ℚ) < ((Nat.sub 128 r : Nat) : ℚ) / 64 := by
      simp only [Nat.sub_eq]
      exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt hr_lt) (by norm_num)
    have harg_eq : (-4 + (r : ℝ) / 32) / 2 = ((-(((Nat.sub 128 r : Nat) : ℚ) / 64) : ℚ) : ℝ) := by
      simp only [Nat.sub_eq]
      rw [Nat.cast_sub hr_lt.le]; push_cast; ring
    rw [harg_eq]
    have hcdf_lo := gaussianCDFRatLower_le mHalf (-(((Nat.sub 128 r : Nat) : ℚ) / 64))
    have hcdf_hi := le_gaussianCDFRatUpper mHalf (-(((Nat.sub 128 r : Nat) : ℚ) / 64))
    have hneg_not_nn : ¬ ((0 : ℚ) ≤ -(((Nat.sub 128 r : Nat) : ℚ) / 64)) :=
      not_le.mpr (neg_lt_zero.mpr hnum_pos)
    rw [gaussianCDFRatLower, ite_eq_right_iff.mpr fun h => absurd h hneg_not_nn, neg_neg] at hcdf_lo
    rw [gaussianCDFRatUpper, ite_eq_right_iff.mpr fun h => absurd h hneg_not_nn, neg_neg] at hcdf_hi
    exact gaussTwoPhiCombine_neg heven_mem hodd_mem hcdf_lo hcdf_hi

theorem gaussTwoPhiFineChecked_mem (r : Nat) :
    (gaussTwoPhiFineChecked r).mem (2 * gaussianCDF ((-4 + (r : ℝ) / 32) / 2)) :=
  gaussTwoPhiFineCheckedAux_mem 16 r

/-! ## 3. Universal `N = 256` Frequency Node Bundle `N4NodeConst` and Soundness -/

/-- Bundled pre-evaluated constants for midpoint node `j ∈ {0, ..., 255}` (`N = 256`). -/
structure N4NodeConst where
  qDi : DInterval
  kappaNormHi : SInt
  dSubHi : SInt
  z0Phase : CInterval
  omegaStep : CInterval
  q3Div6Hi : SInt
  q4Div12Hi : SInt
  q4Div24Hi : SInt
  truncLinHi : SInt
  truncModHi : SInt
deriving Repr, DecidableEq

/-- Sub-function 1: kernel weight norm and initial/step phase enclosures via `cond` + `Option.bind`. -/
def computeN4KernelPhase (j : Nat) : Option (DInterval × SInt × CInterval × CInterval) :=
  cond (Nat.ble (Nat.add j 1) 256)
    (let twoJ1 := Nat.add (Nat.mul 2 j) 1
     let tDi := DInterval.ofURat ⟨twoJ1, 512⟩
     let qDi := DInterval.ofURat ⟨Nat.mul 3 twoJ1, 512⟩
     let rDi := DInterval.ofURat ⟨Nat.sub 512 twoJ1, 512⟩
     Option.bind (DInterval.sinCosChecked (DInterval.mul DInterval.pi tDi)) fun sc0 =>
       cond sc0.1.posGuard
         (let imK2 := DInterval.add (DInterval.divPos (DInterval.mul rDi sc0.2) sc0.1) DInterval.invPiVal
          let k0 : CInterval := ⟨DInterval.divNat rDi 256, DInterval.divNat imK2 256⟩
          Option.bind (CInterval.normHi k0) fun knHi =>
            Option.bind (DInterval.sinCosChecked (DInterval.ofURat ⟨Nat.mul 6 twoJ1, 512⟩)) fun sc6 =>
              let exp12t : CInterval :=
                ⟨DInterval.clampUnit (DInterval.sub (DInterval.sq sc6.2) (DInterval.sq sc6.1)),
                 DInterval.clampUnit (DInterval.mulNat 2 (DInterval.mul sc6.1 sc6.2))⟩
              Option.bind (DInterval.sinCosChecked (DInterval.ofURat ⟨Nat.mul 3 twoJ1, 4096⟩)) fun scs =>
                some (qDi, knHi, CInterval.mul k0 exp12t, ⟨scs.2, DInterval.neg scs.1⟩))
         none)
    none

/-- Sub-function 2: exact rational subinterval integral upper bound `dSubHi` at node `j`. -/
def computeN4SubintervalDHi (j : Nat) : Option SInt :=
  let twoJ1 := Nat.add (Nat.mul 2 j) 1
  let j2 := Nat.mul j j
  let d3 := Nat.add (Nat.add (Nat.mul 3 j2) (Nat.mul 3 j)) 1
  let d4 := Nat.add (Nat.add (Nat.add (Nat.mul 4 (Nat.mul j2 j)) (Nat.mul 6 j2)) (Nat.mul 4 j)) 1
  let pos1 := Nat.add (Nat.mul 1024 d3) (Nat.mul 131072 twoJ1)
  let pos2 := Nat.add (Nat.mul 196608 twoJ1) (Nat.mul 512 d3)
  let neg4 := Nat.mul 3 d4
  cond (Nat.ble (Nat.add neg4 1) pos1 && Nat.ble (Nat.add neg4 1) pos2)
    (some (SInt.min
      (DInterval.ofURat ⟨Nat.sub pos1 neg4, 51539607552⟩).hi
      (DInterval.ofURat ⟨Nat.sub pos2 neg4, 51539607552⟩).hi))
    none

/-- Sub-function 3: polynomial derivative and Hermite–Genocchi truncation upper bounds. -/
def computeN4PolyBounds (degLin degMod : Nat) (qDi : DInterval) :
    SInt × SInt × SInt × SInt × SInt :=
  let q2 := DInterval.sq qDi
  let q3 := DInterval.mul q2 qDi
  let q4 := DInterval.sq q2
  let b0Di := DInterval.divNat q3 6
  let qR := DInterval.mul qDi (DInterval.ofURat ⟨17, 4⟩)
  let trLin := (DInterval.divNat (DInterval.mul b0Di (DInterval.pow qR degLin)) (factNat degLin)).hi
  let trMod := (DInterval.divNat (DInterval.mul b0Di (DInterval.pow qR degMod)) (factNat degMod)).hi
  (b0Di.hi, (DInterval.divNat q4 12).hi, (DInterval.divNat q4 24).hi, trLin, trMod)

/-- Symbolic-degree node builder assembling the 3 small sub-functions via `Option.bind`. -/
def computeN4NodeConstAux (degLin degMod j : Nat) : Option N4NodeConst :=
  Option.bind (computeN4KernelPhase j) fun kp =>
    Option.bind (computeN4SubintervalDHi j) fun dSubHi =>
      let pb := computeN4PolyBounds degLin degMod kp.1
      some ⟨kp.1, kp.2.1, dSubHi, kp.2.2.1, kp.2.2.2,
            pb.1, pb.2.1, pb.2.2.1, pb.2.2.2.1, pb.2.2.2.2⟩

/-- Exact computable builder for node `j < 256` using pure `Nat` GMP primitives. -/
@[inline] def computeN4NodeConst (j : Nat) : Option N4NodeConst :=
  computeN4NodeConstAux 35 45 j

def buildOptionListRangeAux {α : Type} (f : Nat → Option α) : Nat → Nat → Option (List α)
  | 0, _ => some []
  | rem + 1, idx =>
    Option.bind (f idx) fun x =>
      Option.bind (buildOptionListRangeAux f rem (Nat.add idx 1)) fun xs =>
        some (x :: xs)

def computeN4NodeConstList : Option (List N4NodeConst) :=
  buildOptionListRangeAux computeN4NodeConst 256 0

/-- Symbolic-degree semantic specification of `N4NodeConst` at index `j : Fin 256`. -/
def N4NodeConst.ValidAtAux (degLin degMod : Nat) (j : Fin 256) (nc : N4NodeConst) : Prop :=
  let q := n4NodeQ 256 j
  let t := n4NodeT 256 j
  let Rstar : ℝ := 17 / 4
  nc.qDi.mem q ∧
    (∀ H : ℝ, ‖n4WeightKappa 256 H j‖ ≤ nc.kappaNormHi.toReal) ∧
    0 ≤ nc.kappaNormHi.toReal ∧
    n4SubintervalD 256 j ≤ nc.dSubHi.toReal ∧
    nc.z0Phase.mem (n4WeightKappa 256 (-4) j) ∧
    nc.omegaStep.mem (Complex.exp (-(3 / 8 : ℝ) * Complex.I * (t : ℂ))) ∧
    q ^ 3 / 6 ≤ nc.q3Div6Hi.toReal ∧
    q ^ 4 / 12 ≤ nc.q4Div12Hi.toReal ∧
    q ^ 4 / 24 ≤ nc.q4Div24Hi.toReal ∧
    q ^ 3 / 6 * (q * Rstar) ^ degLin / ((degLin : ℕ).factorial : ℝ) ≤ nc.truncLinHi.toReal ∧
    q ^ 3 / 6 * (q * Rstar) ^ degMod / ((degMod : ℕ).factorial : ℝ) ≤ nc.truncModHi.toReal

/-- Semantic specification of `N4NodeConst` at index `j : Fin 256` (`degLin = 35`, `degMod = 45`). -/
abbrev N4NodeConst.ValidAt (j : Fin 256) (nc : N4NodeConst) : Prop :=
  nc.ValidAtAux 35 45 j

private theorem factNat_eq_factorial (n : Nat) : factNat n = n.factorial := by
  have hprod : ∀ fuel lo len : Nat, len ≤ fuel →
      prodRangeAux fuel lo len = ∏ k ∈ Finset.Ico lo (lo + len), (k + 1) := by
    intro fuel
    induction fuel with
    | zero =>
      intro lo len hlen
      have h0 : len = 0 := Nat.eq_zero_of_le_zero hlen
      subst h0; simp [prodRangeAux]
    | succ fuel' ih =>
      intro lo len hlen
      unfold prodRangeAux
      by_cases h0 : len = 0
      · subst h0; simp
      · have hb0 : Nat.beq len 0 = false := beq_false_of_ne h0
        simp only [hb0, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : len = 1
        · subst h1; simp [Nat.add_eq]
        · have hb1 : Nat.beq len 1 = false := beq_false_of_ne h1
          simp only [hb1, Bool.false_eq_true, ↓reduceIte]
          change prodRangeAux fuel' lo (len / 2) *
              prodRangeAux fuel' (lo + len / 2) (len - len / 2) = _
          rw [ih lo (len / 2) (by omega), ih (lo + len / 2) (len - len / 2) (by omega)]
          have hsp : lo + len / 2 + (len - len / 2) = lo + len := by omega
          rw [hsp, Finset.prod_Ico_consecutive _ (by omega) (by omega)]
  unfold factNat
  rw [hprod n 0 n le_rfl, Nat.zero_add, ← Finset.range_eq_Ico]
  exact Finset.prod_range_add_one_eq_factorial n

private theorem computeN4PolyBounds_sound (degLin degMod : Nat) {qDi : DInterval} {q : ℝ}
    (hq : qDi.mem q) :
    q ^ 3 / 6 ≤ (computeN4PolyBounds degLin degMod qDi).1.toReal ∧
      q ^ 4 / 12 ≤ (computeN4PolyBounds degLin degMod qDi).2.1.toReal ∧
      q ^ 4 / 24 ≤ (computeN4PolyBounds degLin degMod qDi).2.2.1.toReal ∧
      q ^ 3 / 6 * (q * (17 / 4 : ℝ)) ^ degLin / ((degLin : ℕ).factorial : ℝ) ≤
        (computeN4PolyBounds degLin degMod qDi).2.2.2.1.toReal ∧
      q ^ 3 / 6 * (q * (17 / 4 : ℝ)) ^ degMod / ((degMod : ℕ).factorial : ℝ) ≤
        (computeN4PolyBounds degLin degMod qDi).2.2.2.2.toReal := by
  unfold computeN4PolyBounds
  have hq2 : (DInterval.sq qDi).mem (q ^ 2) := DInterval.mem_sq hq
  have hq3 : (DInterval.mul (DInterval.sq qDi) qDi).mem (q ^ 3) := by
    simpa [pow_succ] using DInterval.mem_mul hq2 hq
  have hq4 : (DInterval.sq (DInterval.sq qDi)).mem (q ^ 4) := by
    have hm := DInterval.mem_sq hq2
    rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hm
  have hb0 : (DInterval.divNat (DInterval.mul (DInterval.sq qDi) qDi) 6).mem (q ^ 3 / 6) := by
    simpa only [Nat.cast_ofNat] using DInterval.mem_divNat hq3 (by decide : 1 ≤ 6)
  have hq4_12 : q ^ 4 / 12 ≤ (DInterval.divNat (DInterval.sq (DInterval.sq qDi)) 12).hi.toReal :=
    (by simpa only [Nat.cast_ofNat] using DInterval.mem_divNat hq4 (by decide : 1 ≤ 12) :
      (DInterval.divNat (DInterval.sq (DInterval.sq qDi)) 12).mem _).2
  have hq4_24 : q ^ 4 / 24 ≤ (DInterval.divNat (DInterval.sq (DInterval.sq qDi)) 24).hi.toReal :=
    (by simpa only [Nat.cast_ofNat] using DInterval.mem_divNat hq4 (by decide : 1 ≤ 24) :
      (DInterval.divNat (DInterval.sq (DInterval.sq qDi)) 24).mem _).2
  have hR : (DInterval.ofURat ⟨17, 4⟩).mem (17 / 4 : ℝ) := by
    have heq : (17 / 4 : ℝ) = (⟨17, 4⟩ : URat).toReal := by unfold URat.toReal; norm_num
    rw [heq]; exact DInterval.mem_ofURat rfl
  have hqR : (DInterval.mul qDi (DInterval.ofURat ⟨17, 4⟩)).mem (q * (17 / 4 : ℝ)) :=
    DInterval.mem_mul hq hR
  have htrL : q ^ 3 / 6 * (q * (17 / 4 : ℝ)) ^ degLin / ((degLin : ℕ).factorial : ℝ) ≤
      (DInterval.divNat
        (DInterval.mul (DInterval.divNat (DInterval.mul (DInterval.sq qDi) qDi) 6)
          (DInterval.pow (DInterval.mul qDi (DInterval.ofURat ⟨17, 4⟩)) degLin))
        (factNat degLin)).hi.toReal := by
    have hpos : 1 ≤ factNat degLin := by
      rw [factNat_eq_factorial degLin]; exact Nat.factorial_pos degLin
    have hm := (DInterval.mem_divNat (DInterval.mem_mul hb0 (DInterval.mem_pow hqR degLin)) hpos).2
    rw [← factNat_eq_factorial degLin]
    exact hm
  have htrM : q ^ 3 / 6 * (q * (17 / 4 : ℝ)) ^ degMod / ((degMod : ℕ).factorial : ℝ) ≤
      (DInterval.divNat
        (DInterval.mul (DInterval.divNat (DInterval.mul (DInterval.sq qDi) qDi) 6)
          (DInterval.pow (DInterval.mul qDi (DInterval.ofURat ⟨17, 4⟩)) degMod))
        (factNat degMod)).hi.toReal := by
    have hpos : 1 ≤ factNat degMod := by
      rw [factNat_eq_factorial degMod]; exact Nat.factorial_pos degMod
    have hm := (DInterval.mem_divNat (DInterval.mem_mul hb0 (DInterval.mem_pow hqR degMod)) hpos).2
    rw [← factNat_eq_factorial degMod]
    exact hm
  exact ⟨hb0.2, hq4_12, hq4_24, htrL, htrM⟩

private theorem computeN4SubintervalDHi_sound (j : Fin 256) {dSubHi : SInt}
    (h : computeN4SubintervalDHi j.val = some dSubHi) :
    n4SubintervalD 256 j ≤ dSubHi.toReal := by
  unfold computeN4SubintervalDHi at h
  obtain ⟨hd_guard, hd_some⟩ := guard_cond_eq_some h
  injection hd_some with hd_eq
  subst hd_eq
  rw [Bool.and_eq_true] at hd_guard
  have hp1 : 3 * (4 * (j.val * j.val * j.val) + 6 * (j.val * j.val) + 4 * j.val + 1) <
      1024 * (3 * (j.val * j.val) + 3 * j.val + 1) + 131072 * (2 * j.val + 1) :=
    Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hd_guard.1)
  have hp2 : 3 * (4 * (j.val * j.val * j.val) + 6 * (j.val * j.val) + 4 * j.val + 1) <
      196608 * (2 * j.val + 1) + 512 * (3 * (j.val * j.val) + 3 * j.val + 1) :=
    Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hd_guard.2)
  rw [SInt.toReal_min]
  unfold n4SubintervalD
  dsimp only
  rw [Nat.cast_ofNat]
  have hi1_eq :
      (((j.val : ℝ) + 1) / 256) ^ 3 / 3 - (((j.val : ℝ) + 1) / 256) ^ 4 / 4 +
        (((j.val : ℝ) + 1) / 256) ^ 2 / 6 -
        (((j.val : ℝ) / 256) ^ 3 / 3 - ((j.val : ℝ) / 256) ^ 4 / 4 +
          ((j.val : ℝ) / 256) ^ 2 / 6) =
      (⟨Nat.sub
          (Nat.add (Nat.mul 1024 (Nat.add (Nat.add (Nat.mul 3 (Nat.mul j.val j.val)) (Nat.mul 3 j.val)) 1))
            (Nat.mul 131072 (Nat.add (Nat.mul 2 j.val) 1)))
          (Nat.mul 3 (Nat.add (Nat.add (Nat.add (Nat.mul 4 (Nat.mul (Nat.mul j.val j.val) j.val))
            (Nat.mul 6 (Nat.mul j.val j.val))) (Nat.mul 4 j.val)) 1)),
        51539607552⟩ : URat).toReal := by
    change _ = (⟨1024 * (3 * (j.val * j.val) + 3 * j.val + 1) + 131072 * (2 * j.val + 1) -
        3 * (4 * (j.val * j.val * j.val) + 6 * (j.val * j.val) + 4 * j.val + 1),
        51539607552⟩ : URat).toReal
    unfold URat.toReal
    rw [Nat.cast_sub hp1.le]
    push_cast; ring
  have hi2_eq :
      (((j.val : ℝ) + 1) / 256) ^ 2 / 4 + (((j.val : ℝ) + 1) / 256) ^ 3 / 6 -
        (((j.val : ℝ) + 1) / 256) ^ 4 / 4 -
        (((j.val : ℝ) / 256) ^ 2 / 4 + ((j.val : ℝ) / 256) ^ 3 / 6 -
          ((j.val : ℝ) / 256) ^ 4 / 4) =
      (⟨Nat.sub
          (Nat.add (Nat.mul 196608 (Nat.add (Nat.mul 2 j.val) 1))
            (Nat.mul 512 (Nat.add (Nat.add (Nat.mul 3 (Nat.mul j.val j.val)) (Nat.mul 3 j.val)) 1)))
          (Nat.mul 3 (Nat.add (Nat.add (Nat.add (Nat.mul 4 (Nat.mul (Nat.mul j.val j.val) j.val))
            (Nat.mul 6 (Nat.mul j.val j.val))) (Nat.mul 4 j.val)) 1)),
        51539607552⟩ : URat).toReal := by
    change _ = (⟨196608 * (2 * j.val + 1) + 512 * (3 * (j.val * j.val) + 3 * j.val + 1) -
        3 * (4 * (j.val * j.val * j.val) + 6 * (j.val * j.val) + 4 * j.val + 1),
        51539607552⟩ : URat).toReal
    unfold URat.toReal
    rw [Nat.cast_sub hp2.le]
    push_cast; ring
  rw [hi1_eq, hi2_eq]
  exact min_le_min (DInterval.mem_ofURat rfl).2 (DInterval.mem_ofURat rfl).2

private theorem computeN4KernelPhase_sound (j : Fin 256)
    {qDi : DInterval} {knHi : SInt} {z0 omega : CInterval}
    (h : computeN4KernelPhase j.val = some (qDi, knHi, z0, omega)) :
    qDi.mem (n4NodeQ 256 j) ∧
      (∀ H : ℝ, ‖n4WeightKappa 256 H j‖ ≤ knHi.toReal) ∧
      0 ≤ knHi.toReal ∧
      z0.mem (n4WeightKappa 256 (-4) j) ∧
      omega.mem (Complex.exp (-(3 / 8 : ℝ) * Complex.I * (n4NodeT 256 j : ℂ))) := by
  unfold computeN4KernelPhase at h
  obtain ⟨_, h⟩ := guard_cond_eq_some h
  obtain ⟨⟨sinPt, cosPt⟩, hsc0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hsin_pos, h⟩ := guard_cond_eq_some h
  obtain ⟨knVal, hkn, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨s6, c6⟩, hsc6, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ss, cs⟩, hscs, h⟩ := Option.bind_eq_some_iff.mp h
  injection h with htuple
  rcases Prod.mk.inj htuple with ⟨hq_id, hrest1⟩
  rcases Prod.mk.inj hrest1 with ⟨hkn_id, hrest2⟩
  rcases Prod.mk.inj hrest2 with ⟨hz0_id, homega_id⟩
  subst hq_id; subst hkn_id; subst hz0_id; subst homega_id
  have htDi_mem : (DInterval.ofURat ⟨Nat.add (Nat.mul 2 j.val) 1, 512⟩).mem (n4NodeT 256 j) := by
    have ht_eq : n4NodeT 256 j = (⟨2 * j.val + 1, 512⟩ : URat).toReal := by
      unfold n4NodeT URat.toReal; push_cast; ring
    rw [ht_eq]; exact DInterval.mem_ofURat rfl
  have hqDi_mem : (DInterval.ofURat ⟨Nat.mul 3 (Nat.add (Nat.mul 2 j.val) 1), 512⟩).mem
      (n4NodeQ 256 j) := by
    have hq_eq : n4NodeQ 256 j = (⟨3 * (2 * j.val + 1), 512⟩ : URat).toReal := by
      unfold n4NodeQ n4NodeT URat.toReal; push_cast; ring
    rw [hq_eq]; exact DInterval.mem_ofURat rfl
  have hrDi_mem : (DInterval.ofURat ⟨Nat.sub 512 (Nat.add (Nat.mul 2 j.val) 1), 512⟩).mem
      (1 - n4NodeT 256 j) := by
    have hle : 2 * j.val + 1 ≤ 512 := by omega
    have hr_eq : 1 - n4NodeT 256 j = (⟨512 - (2 * j.val + 1), 512⟩ : URat).toReal := by
      unfold n4NodeT URat.toReal; rw [Nat.cast_sub hle]; push_cast; ring
    rw [hr_eq]; exact DInterval.mem_ofURat rfl
  obtain ⟨hsinPt, hcosPt⟩ := DInterval.mem_sinCosChecked hsc0
    (DInterval.mem_mul DInterval.mem_pi htDi_mem)
  have himK2_mem :
      (DInterval.add
        (DInterval.divPos
          (DInterval.mul (DInterval.ofURat ⟨Nat.sub 512 (Nat.add (Nat.mul 2 j.val) 1), 512⟩) cosPt)
          sinPt)
        DInterval.invPiVal).mem (prawitzCotReal (n4NodeT 256 j)) := by
    unfold prawitzCotReal
    have hquot :
        (DInterval.divPos
          (DInterval.mul (DInterval.ofURat ⟨Nat.sub 512 (Nat.add (Nat.mul 2 j.val) 1), 512⟩) cosPt)
          sinPt).mem
        ((1 - n4NodeT 256 j) * (Real.cos (Real.pi * n4NodeT 256 j) / Real.sin (Real.pi * n4NodeT 256 j))) := by
      rw [← mul_div_assoc]
      exact DInterval.mem_divPos hsin_pos (DInterval.mem_mul hrDi_mem hcosPt) hsinPt
    exact DInterval.mem_add hquot DInterval.mem_invPiVal
  have hk0_mem :
      (⟨DInterval.divNat (DInterval.ofURat ⟨Nat.sub 512 (Nat.add (Nat.mul 2 j.val) 1), 512⟩) 256,
        DInterval.divNat
          (DInterval.add
            (DInterval.divPos
              (DInterval.mul (DInterval.ofURat ⟨Nat.sub 512 (Nat.add (Nat.mul 2 j.val) 1), 512⟩) cosPt)
              sinPt)
            DInterval.invPiVal) 256⟩ : CInterval).mem
      (((1 / (256 : ℝ) : ℝ) : ℂ) * prawitzKernelK2 (n4NodeT 256 j)) := by
    have hk2_re : (((1 / (256 : ℝ) : ℝ) : ℂ) * prawitzKernelK2 (n4NodeT 256 j)).re =
        (1 - n4NodeT 256 j) / (256 : ℕ) := by
      unfold prawitzKernelK2 prawitzKernelK
      simp [Complex.mul_re, Complex.add_re]; ring
    have hk2_im : (((1 / (256 : ℝ) : ℝ) : ℂ) * prawitzKernelK2 (n4NodeT 256 j)).im =
        prawitzCotReal (n4NodeT 256 j) / (256 : ℕ) := by
      unfold prawitzKernelK2 prawitzKernelK
      simp [Complex.mul_im, Complex.add_im]; ring
    exact ⟨by rw [hk2_re]; exact DInterval.mem_divNat hrDi_mem (by decide),
           by rw [hk2_im]; exact DInterval.mem_divNat himK2_mem (by decide)⟩
  have hkn_le_k0 := CInterval.norm_le_normHi hkn hk0_mem
  have hkappa_norm : ∀ H : ℝ, ‖n4WeightKappa 256 H j‖ ≤ knVal.toReal := by
    intro H
    unfold n4WeightKappa
    rw [norm_mul]
    have hexp_norm : ‖Complex.exp (-3 * Complex.I * (n4NodeT 256 j : ℂ) * (H : ℂ))‖ = 1 := by
      have : -3 * Complex.I * (n4NodeT 256 j : ℂ) * (H : ℂ) =
          ((-3 * n4NodeT 256 j * H : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, mul_one, Nat.cast_ofNat]
    exact hkn_le_k0
  have hkn_nn : 0 ≤ knVal.toReal := (norm_nonneg _).trans (hkappa_norm 0)
  have hsixT_mem : (DInterval.ofURat ⟨Nat.mul 6 (Nat.add (Nat.mul 2 j.val) 1), 512⟩).mem
      (6 * n4NodeT 256 j) := by
    have h6 : 6 * n4NodeT 256 j = (⟨6 * (2 * j.val + 1), 512⟩ : URat).toReal := by
      unfold n4NodeT URat.toReal; push_cast; ring
    rw [h6]; exact DInterval.mem_ofURat rfl
  obtain ⟨hs6, hc6⟩ := DInterval.mem_sinCosChecked hsc6 hsixT_mem
  have hexp12_mem :
      (⟨DInterval.clampUnit (DInterval.sub (DInterval.sq c6) (DInterval.sq s6)),
        DInterval.clampUnit (DInterval.mulNat 2 (DInterval.mul s6 c6))⟩ : CInterval).mem
      (Complex.exp (-3 * Complex.I * (n4NodeT 256 j : ℂ) * ((-4 : ℝ) : ℂ))) := by
    have hang : -3 * Complex.I * (n4NodeT 256 j : ℂ) * ((-4 : ℝ) : ℂ) =
        ((12 * n4NodeT 256 j : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hang, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hc12 : Real.cos (12 * n4NodeT 256 j) =
        Real.cos (6 * n4NodeT 256 j) ^ 2 - Real.sin (6 * n4NodeT 256 j) ^ 2 := by
      have : 12 * n4NodeT 256 j = 2 * (6 * n4NodeT 256 j) := by ring
      rw [this, Real.cos_two_mul']
    have hs12 : Real.sin (12 * n4NodeT 256 j) =
        (2 : ℕ) * (Real.sin (6 * n4NodeT 256 j) * Real.cos (6 * n4NodeT 256 j)) := by
      have : 12 * n4NodeT 256 j = 2 * (6 * n4NodeT 256 j) := by ring
      rw [this, Real.sin_two_mul]; push_cast; ring
    refine ⟨?_, ?_⟩
    · have hre12 :
          ((Real.cos (12 * n4NodeT 256 j) : ℂ) +
            (Real.sin (12 * n4NodeT 256 j) : ℂ) * Complex.I).re =
          Real.cos (12 * n4NodeT 256 j) := by
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]; ring
      rw [hre12]
      refine DInterval.mem_clampUnit ?_ (Real.neg_one_le_cos _) (Real.cos_le_one _)
      rw [hc12]
      exact DInterval.mem_sub (DInterval.mem_sq hc6) (DInterval.mem_sq hs6)
    · have him12 :
          ((Real.cos (12 * n4NodeT 256 j) : ℂ) +
            (Real.sin (12 * n4NodeT 256 j) : ℂ) * Complex.I).im =
          Real.sin (12 * n4NodeT 256 j) := by
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]; ring
      rw [him12]
      refine DInterval.mem_clampUnit ?_ (Real.neg_one_le_sin _) (Real.sin_le_one _)
      rw [hs12]
      exact DInterval.mem_mulNat 2 (DInterval.mem_mul hs6 hc6)
  have hz0_mem :
      (CInterval.mul
        ⟨DInterval.divNat (DInterval.ofURat ⟨Nat.sub 512 (Nat.add (Nat.mul 2 j.val) 1), 512⟩) 256,
          DInterval.divNat
            (DInterval.add
              (DInterval.divPos
                (DInterval.mul (DInterval.ofURat ⟨Nat.sub 512 (Nat.add (Nat.mul 2 j.val) 1), 512⟩) cosPt)
                sinPt)
              DInterval.invPiVal) 256⟩
        ⟨DInterval.clampUnit (DInterval.sub (DInterval.sq c6) (DInterval.sq s6)),
          DInterval.clampUnit (DInterval.mulNat 2 (DInterval.mul s6 c6))⟩).mem
      (n4WeightKappa 256 (-4) j) := by
    unfold n4WeightKappa; rw [Nat.cast_ofNat]
    exact CInterval.mem_mul hk0_mem hexp12_mem
  have hstep_mem : (DInterval.ofURat ⟨Nat.mul 3 (Nat.add (Nat.mul 2 j.val) 1), 4096⟩).mem
      ((3 / 8 : ℝ) * n4NodeT 256 j) := by
    have hs_eq : (3 / 8 : ℝ) * n4NodeT 256 j = (⟨3 * (2 * j.val + 1), 4096⟩ : URat).toReal := by
      unfold n4NodeT URat.toReal; push_cast; ring
    rw [hs_eq]; exact DInterval.mem_ofURat rfl
  obtain ⟨hss, hcs⟩ := DInterval.mem_sinCosChecked hscs hstep_mem
  have homega_mem : (CInterval.mk cs (DInterval.neg ss)).mem
      (Complex.exp (-(3 / 8 : ℝ) * Complex.I * (n4NodeT 256 j : ℂ))) := by
    have hang : -(3 / 8 : ℝ) * Complex.I * (n4NodeT 256 j : ℂ) =
        ((-(3 / 8 * n4NodeT 256 j) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hang, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    refine ⟨?_, ?_⟩
    · have hreo :
          ((Real.cos (-(3 / 8 * n4NodeT 256 j)) : ℂ) +
            (Real.sin (-(3 / 8 * n4NodeT 256 j)) : ℂ) * Complex.I).re =
          Real.cos (3 / 8 * n4NodeT 256 j) := by
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Real.cos_neg]; ring
      rw [hreo]; exact hcs
    · have himo :
          ((Real.cos (-(3 / 8 * n4NodeT 256 j)) : ℂ) +
            (Real.sin (-(3 / 8 * n4NodeT 256 j)) : ℂ) * Complex.I).im =
          -Real.sin (3 / 8 * n4NodeT 256 j) := by
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Real.sin_neg]; ring
      rw [himo]; exact DInterval.mem_neg hss
  exact ⟨hqDi_mem, hkappa_norm, hkn_nn, hz0_mem, homega_mem⟩

private theorem computeN4NodeConstAux_sound (degLin degMod : Nat) (j : Fin 256)
    {nc : N4NodeConst} (h : computeN4NodeConstAux degLin degMod j.val = some nc) :
    nc.ValidAtAux degLin degMod j := by
  unfold computeN4NodeConstAux at h
  obtain ⟨⟨qDi, knHi, z0, omega⟩, hkp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨dSubHi, hd, hnc_some⟩ := Option.bind_eq_some_iff.mp h
  injection hnc_some with hnc
  subst hnc
  obtain ⟨hq, hkn, hkn_nn, hz0, homega⟩ := computeN4KernelPhase_sound j hkp
  have hdSub := computeN4SubintervalDHi_sound j hd
  have hpb := computeN4PolyBounds_sound degLin degMod hq
  exact ⟨hq, hkn, hkn_nn, hdSub, hz0, homega, hpb.1, hpb.2.1, hpb.2.2.1, hpb.2.2.2.1, hpb.2.2.2.2⟩

theorem computeN4NodeConst_sound (j : Fin 256) {nc : N4NodeConst}
    (h : computeN4NodeConst j.val = some nc) :
    nc.ValidAt j :=
  computeN4NodeConstAux_sound 35 45 j h

/-! ## 4. Modular 16-Node Literal Chunks Certified by `prawitz_kernel_eq_rfl` -/

private theorem buildListRangeAux_add {α : Type} (f : Nat → α) (a b idx : Nat) :
    buildListRangeAux f (a + b) idx =
      buildListRangeAux f a idx ++ buildListRangeAux f b (idx + a) := by
  induction a generalizing idx with
  | zero => simp [buildListRangeAux]
  | succ a' ih =>
    rw [Nat.succ_add]
    simp only [buildListRangeAux, Nat.add_eq, List.cons_append]
    rw [ih (idx + 1)]
    exact congrArg (fun k => f idx :: (buildListRangeAux f a' (idx + 1) ++ buildListRangeAux f b k))
      (by omega)

private theorem buildOptionListRangeAux_add {α : Type} (f : Nat → Option α)
    (a b idx : Nat) {xs ys : List α}
    (hx : buildOptionListRangeAux f a idx = some xs)
    (hy : buildOptionListRangeAux f b (idx + a) = some ys) :
    buildOptionListRangeAux f (a + b) idx = some (xs ++ ys) := by
  induction a generalizing idx xs with
  | zero =>
    unfold buildOptionListRangeAux at hx
    injection hx with hxs
    subst hxs
    simpa using hy
  | succ a' ih =>
    unfold buildOptionListRangeAux at hx
    obtain ⟨x, hf, hrest_eq⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨rest, hrest, hcons⟩ := Option.bind_eq_some_iff.mp hrest_eq
    injection hcons with hxs
    subst hxs
    rw [Nat.succ_add]
    unfold buildOptionListRangeAux
    have hy' : buildOptionListRangeAux f b (Nat.add idx 1 + a') = some ys := by
      rwa [show Nat.add idx 1 + a' = idx + (a' + 1) by simp only [Nat.add_eq]; omega]
    rw [hf, Option.bind_some, ih (Nat.add idx 1) hrest hy', Option.bind_some]
    simp only [List.cons_append]

def n4TwoPhiChunk0 : List DInterval := [
  ⟨⟨false, 52458232709833192⟩, ⟨false, 52458232712591676⟩⟩, ⟨⟨false, 54434094563558460⟩, ⟨false, 54434094566311990⟩⟩,
  ⟨⟨false, 56472178079601896⟩, ⟨false, 56472178082350316⟩⟩, ⟨⟨false, 58573929498823138⟩, ⟨false, 58573929501566290⟩⟩,
  ⟨⟨false, 60740808672425136⟩, ⟨false, 60740808675162858⟩⟩, ⟨⟨false, 62974288399791806⟩, ⟨false, 62974288402523928⟩⟩,
  ⟨⟨false, 65275853732971712⟩, ⟨false, 65275853735698066⟩⟩, ⟨⟨false, 67647001247640376⟩, ⟨false, 67647001250360786⟩⟩,
  ⟨⟨false, 70089238280418486⟩, ⟨false, 70089238283132772⟩⟩, ⟨⟨false, 72604082132469572⟩, ⟨false, 72604082135177558⟩⟩,
  ⟨⟨false, 75193059239348560⟩, ⟨false, 75193059242050056⟩⟩, ⟨⟨false, 77857704307121848⟩, ⟨false, 77857704309816664⟩⟩,
  ⟨⟨false, 80599559414830312⟩, ⟨false, 80599559417518256⟩⟩, ⟨⟨false, 83420173083418842⟩, ⟨false, 83420173086099714⟩⟩,
  ⟨⟨false, 86321099311309290⟩, ⟨false, 86321099313982890⟩⟩, ⟨⟨false, 89303896576848546⟩, ⟨false, 89303896579514670⟩⟩,
  ⟨⟨false, 92370126807919212⟩, ⟨false, 92370126810577652⟩⟩, ⟨⟨false, 95521354319057324⟩, ⟨false, 95521354321707862⟩⟩,
  ⟨⟨false, 98759144716479552⟩, ⟨false, 98759144719121976⟩⟩, ⟨⟨false, 102085063771481258⟩, ⟨false, 102085063774115346⟩⟩,
  ⟨⟨false, 105500676262726394⟩, ⟨false, 105500676265351918⟩⟩, ⟨⟨false, 109007544788010888⟩, ⟨false, 109007544790627624⟩⟩,
  ⟨⟨false, 112607228546142202⟩, ⟨false, 112607228548749914⟩⟩, ⟨⟨false, 116301282089639398⟩, ⟨false, 116301282092237848⟩⟩,
  ⟨⟨false, 120091254049020288⟩, ⟨false, 120091254051609240⟩⟩, ⟨⟨false, 123978685829504552⟩, ⟨false, 123978685832083760⟩⟩,
  ⟨⟨false, 127965110281024428⟩, ⟨false, 127965110283593642⟩⟩, ⟨⟨false, 132052050342497316⟩, ⟨false, 132052050345056286⟩⟩,
  ⟨⟨false, 136241017661377364⟩, ⟨false, 136241017663925834⟩⟩, ⟨⟨false, 140533511189565576⟩, ⟨false, 140533511192103286⟩⟩
]

def n4TwoPhiChunk1 : List DInterval := [
  ⟨⟨false, 144931015756820364⟩, ⟨false, 144931015759347054⟩⟩, ⟨⟨false, 149435000622872314⟩, ⟨false, 149435000625387712⟩⟩,
  ⟨⟨false, 154046918009508116⟩, ⟨false, 154046918012011954⟩⟩, ⟨⟨false, 158768201613949456⟩, ⟨false, 158768201616441458⟩⟩,
  ⟨⟨false, 163600265104912310⟩, ⟨false, 163600265107392200⟩⟩, ⟨⟨false, 168544500602791042⟩, ⟨false, 168544500605258538⟩⟩,
  ⟨⟨false, 173602277145469412⟩, ⟨false, 173602277147924232⟩⟩, ⟨⟨false, 178774939141317220⟩, ⟨false, 178774939143759074⟩⟩,
  ⟨⟨false, 184063804810986384⟩, ⟨false, 184063804813414978⟩⟩, ⟨⟨false, 189470164619673932⟩, ⟨false, 189470164622088976⟩⟩,
  ⟨⟨false, 194995279701571446⟩, ⟨false, 194995279703972642⟩⟩, ⟨⟨false, 200640380278270528⟩, ⟨false, 200640380280657572⟩⟩,
  ⟨⟨false, 206406664072942292⟩, ⟨false, 206406664075314882⟩⟩, ⟨⟨false, 212295294722154956⟩, ⟨false, 212295294724512788⟩⟩,
  ⟨⟨false, 218307400187237632⟩, ⟨false, 218307400189580392⟩⟩, ⟨⟨false, 224444071167139994⟩, ⟨false, 224444071169467372⟩⟩,
  ⟨⟨false, 230706359514776730⟩, ⟨false, 230706359517088412⟩⟩, ⟨⟨false, 237095276658882142⟩, ⟨false, 237095276661177806⟩⟩,
  ⟨⟨false, 243611792033434096⟩, ⟨false, 243611792035713426⟩⟩, ⟨⟨false, 250256831516737522⟩, ⟨false, 250256831519000198⟩⟩,
  ⟨⟨false, 257031275882285552⟩, ⟨false, 257031275884531244⟩⟩, ⟨⟨false, 263935959263541282⟩, ⟨false, 263935959265769668⟩⟩,
  ⟨⟨false, 270971667634804936⟩, ⟨false, 270971667637015686⟩⟩, ⟨⟨false, 278139137310349338⟩, ⟨false, 278139137312542120⟩⟩,
  ⟨⟨false, 285439053464021810⟩, ⟨false, 285439053466196296⟩⟩, ⟨⟨false, 292872048671521906⟩, ⟨false, 292872048673677760⟩⟩,
  ⟨⟨false, 300438701477572242⟩, ⟨false, 300438701479709128⟩⟩, ⟨⟨false, 308139534990203998⟩, ⟨false, 308139534992321584⟩⟩,
  ⟨⟨false, 315975015504378914⟩, ⟨false, 315975015506476858⟩⟩, ⟨⟨false, 323945551157166354⟩, ⟨false, 323945551159244318⟩⟩
]

def n4TwoPhiChunk2 : List DInterval := [
  ⟨⟨false, 332051490616686614⟩, ⟨false, 332051490618744260⟩⟩, ⟨⟨false, 340293121807020550⟩, ⟨false, 340293121809057538⟩⟩,
  ⟨⟨false, 348670670671270250⟩, ⟨false, 348670670673286236⟩⟩, ⟨⟨false, 357184299974936358⟩, ⟨false, 357184299976931004⟩⟩,
  ⟨⟨false, 365834108151754370⟩, ⟨false, 365834108153727334⟩⟩, ⟨⟨false, 374620128194104746⟩, ⟨false, 374620128196055686⟩⟩,
  ⟨⟨false, 383542326590080328⟩, ⟨false, 383542326592008906⟩⟩, ⟨⟨false, 392600602309259036⟩, ⟨false, 392600602311164908⟩⟩,
  ⟨⟨false, 401794785839190026⟩, ⟨false, 401794785841072848⟩⟩, ⟨⟨false, 411124638274557916⟩, ⟨false, 411124638276417356⟩⟩,
  ⟨⟨false, 420589850460941896⟩, ⟨false, 420589850462777608⟩⟩, ⟨⟨false, 430190042195034638⟩, ⟨false, 430190042196846286⟩⟩,
  ⟨⟨false, 439924761483130308⟩, ⟨false, 439924761484917556⟩⟩, ⟨⟨false, 449793483859631132⟩, ⟨false, 449793483861393642⟩⟩,
  ⟨⟨false, 459795611767258504⟩, ⟨false, 459795611768995942⟩⟩, ⟨⟨false, 469930474000587200⟩, ⟨false, 469930474002299234⟩⟩,
  ⟨⟨false, 480197325214450170⟩, ⟨false, 480197325216136470⟩⟩, ⟨⟨false, 490595345498686688⟩, ⟨false, 490595345500346922⟩⟩,
  ⟨⟨false, 501123640020628340⟩, ⟨false, 501123640022262184⟩⟩, ⟨⟨false, 511781238736635706⟩, ⟨false, 511781238738242836⟩⟩,
  ⟨⟨false, 522567096173913546⟩, ⟨false, 522567096175493638⟩⟩, ⟨⟨false, 533480091283744108⟩, ⟨false, 533480091285296846⟩⟩,
  ⟨⟨false, 544519027367187056⟩, ⟨false, 544519027368712126⟩⟩, ⟨⟨false, 555682632074200206⟩, ⟨false, 555682632075697290⟩⟩,
  ⟨⟨false, 566969557477038480⟩, ⟨false, 566969557478507272⟩⟩, ⟨⟨false, 578378380218688940⟩, ⟨false, 578378380220129136⟩⟩,
  ⟨⟨false, 589907601736997806⟩, ⟨false, 589907601738409098⟩⟩, ⟨⟨false, 601555648565041142⟩, ⟨false, 601555648566423240⟩⟩,
  ⟨⟨false, 613320872708184680⟩, ⟨false, 613320872709537286⟩⟩, ⟨⟨false, 625201552098169884⟩, ⟨false, 625201552099492712⟩⟩
]

def n4TwoPhiChunk3 : List DInterval := [
  ⟨⟨false, 637195891124453670⟩, ⟨false, 637195891125746432⟩⟩, ⟨⟨false, 649302021242917582⟩, ⟨false, 649302021244179998⟩⟩,
  ⟨⟨false, 661518001661949648⟩, ⟨false, 661518001663181442⟩⟩, ⟨⟨false, 673841820105788250⟩, ⟨false, 673841820106989154⟩⟩,
  ⟨⟨false, 686271393654902642⟩, ⟨false, 686271393656072388⟩⟩, ⟨⟨false, 698804569663069426⟩, ⟨false, 698804569664207756⟩⟩,
  ⟨⟨false, 711439126750688426⟩, ⟨false, 711439126751795086⟩⟩, ⟨⟨false, 724172775873765388⟩, ⟨false, 724172775874840130⟩⟩,
  ⟨⟨false, 737003161467872878⟩, ⟨false, 737003161468915458⟩⟩, ⟨⟨false, 749927862666284948⟩, ⟨false, 749927862667295132⟩⟩,
  ⟨⟨false, 762944394591365790⟩, ⟨false, 762944394592343346⟩⟩, ⟨⟨false, 776050209718177876⟩, ⟨false, 776050209719122580⟩⟩,
  ⟨⟨false, 789242699309161428⟩, ⟨false, 789242699310073066⟩⟩, ⟨⟨false, 802519194918624372⟩, ⟨false, 802519194919502728⟩⟩,
  ⟨⟨false, 815876969965670714⟩, ⟨false, 815876969966515588⟩⟩, ⟨⟨false, 829313241374085706⟩, ⟨false, 829313241374896902⟩⟩,
  ⟨⟨false, 842825171277588294⟩, ⟨false, 842825171278365618⟩⟩, ⟨⟨false, 856409868788755644⟩, ⟨false, 856409868789498916⟩⟩,
  ⟨⟨false, 870064391829821050⟩, ⟨false, 870064391830530094⟩⟩, ⟨⟨false, 883785749023445530⟩, ⟨false, 883785749024120182⟩⟩,
  ⟨⟨false, 897570901641465130⟩, ⟨false, 897570901642105226⟩⟩, ⟨⟨false, 911416765609520558⟩, ⟨false, 911416765610125948⟩⟩,
  ⟨⟨false, 925320213565383532⟩, ⟨false, 925320213565954072⟩⟩, ⟨⟨false, 939278076968705176⟩, ⟨false, 939278076969240728⟩⟩,
  ⟨⟨false, 953287148259826358⟩, ⟨false, 953287148260326796⟩⟩, ⟨⟨false, 967344183065208080⟩, ⟨false, 967344183065673280⟩⟩,
  ⟨⟨false, 981445902446961970⟩, ⟨false, 981445902447391822⟩⟩, ⟨⟨false, 995588995193887126⟩, ⟨false, 995588995194281528⟩⟩,
  ⟨⟨false, 1009770120151349638⟩, ⟨false, 1009770120151708494⟩⟩, ⟨⟨false, 1023985908587275818⟩, ⟨false, 1023985908587599040⟩⟩
]

def n4TwoPhiChunk4 : List DInterval := [
  ⟨⟨false, 1038232966591469082⟩, ⟨false, 1038232966591756592⟩⟩, ⟨⟨false, 1052507877505404154⟩, ⟨false, 1052507877505655882⟩⟩,
  ⟨⟨false, 1066807204379600558⟩, ⟨false, 1066807204379816440⟩⟩, ⟨⟨false, 1081127492455630570⟩, ⟨false, 1081127492455810558⟩⟩,
  ⟨⟨false, 1095465271669774978⟩, ⟨false, 1095465271669919028⟩⟩, ⟨⟨false, 1109817059175303080⟩, ⟨false, 1109817059175411154⟩⟩,
  ⟨⟨false, 1124179361880321696⟩, ⟨false, 1124179361880393770⟩⟩, ⟨⟨false, 1138548678998111420⟩, ⟨false, 1138548678998147476⟩⟩,
  ⟨⟨false, 1152921504606846976⟩, ⟨false, 1152921504606846976⟩⟩, ⟨⟨false, 1167294330215546476⟩, ⟨false, 1167294330215582532⟩⟩,
  ⟨⟨false, 1181663647333300182⟩, ⟨false, 1181663647333372256⟩⟩, ⟨⟨false, 1196025950038282798⟩, ⟨false, 1196025950038390872⟩⟩,
  ⟨⟨false, 1210377737543774924⟩, ⟨false, 1210377737543918974⟩⟩, ⟨⟨false, 1224715516757883394⟩, ⟨false, 1224715516758063382⟩⟩,
  ⟨⟨false, 1239035804833877512⟩, ⟨false, 1239035804834093394⟩⟩, ⟨⟨false, 1253335131708038070⟩, ⟨false, 1253335131708289798⟩⟩,
  ⟨⟨false, 1267610042621937360⟩, ⟨false, 1267610042622224870⟩⟩, ⟨⟨false, 1281857100626094912⟩, ⟨false, 1281857100626418134⟩⟩,
  ⟨⟨false, 1296072889061985458⟩, ⟨false, 1296072889062344314⟩⟩, ⟨⟨false, 1310254014019412424⟩, ⟨false, 1310254014019806826⟩⟩,
  ⟨⟨false, 1324397106766302130⟩, ⟨false, 1324397106766731982⟩⟩, ⟨⟨false, 1338498826148020672⟩, ⟨false, 1338498826148485872⟩⟩,
  ⟨⟨false, 1352555860953367156⟩, ⟨false, 1352555860953867594⟩⟩, ⟨⟨false, 1366564932244453224⟩, ⟨false, 1366564932244988776⟩⟩,
  ⟨⟨false, 1380522795647739880⟩, ⟨false, 1380522795648310420⟩⟩, ⟨⟨false, 1394426243603568004⟩, ⟨false, 1394426243604173394⟩⟩,
  ⟨⟨false, 1408272107571588726⟩, ⟨false, 1408272107572228822⟩⟩, ⟨⟨false, 1422057260189573770⟩, ⟨false, 1422057260190248422⟩⟩,
  ⟨⟨false, 1435778617383163858⟩, ⟨false, 1435778617383872902⟩⟩, ⟨⟨false, 1449433140424195036⟩, ⟨false, 1449433140424938308⟩⟩
]

def n4TwoPhiChunk5 : List DInterval := [
  ⟨⟨false, 1463017837935328334⟩, ⟨false, 1463017837936105658⟩⟩, ⟨⟨false, 1476529767838797050⟩, ⟨false, 1476529767839608246⟩⟩,
  ⟨⟨false, 1489966039247178364⟩, ⟨false, 1489966039248023238⟩⟩, ⟨⟨false, 1503323814294191224⟩, ⟨false, 1503323814295069580⟩⟩,
  ⟨⟨false, 1516600309903620886⟩, ⟨false, 1516600309904532524⟩⟩, ⟨⟨false, 1529792799494571372⟩, ⟨false, 1529792799495516076⟩⟩,
  ⟨⟨false, 1542898614621350606⟩, ⟨false, 1542898614622328162⟩⟩, ⟨⟨false, 1555915146546398820⟩, ⟨false, 1555915146547409004⟩⟩,
  ⟨⟨false, 1568839847744778494⟩, ⟨false, 1568839847745821074⟩⟩, ⟨⟨false, 1581670233338853822⟩, ⟨false, 1581670233339928564⟩⟩,
  ⟨⟨false, 1594403882461898866⟩, ⟨false, 1594403882463005526⟩⟩, ⟨⟨false, 1607038439549486196⟩, ⟨false, 1607038439550624526⟩⟩,
  ⟨⟨false, 1619571615557621564⟩, ⟨false, 1619571615558791310⟩⟩, ⟨⟨false, 1632001189106704798⟩, ⟨false, 1632001189107905702⟩⟩,
  ⟨⟨false, 1644325007550512510⟩, ⟨false, 1644325007551744304⟩⟩, ⟨⟨false, 1656540987969513954⟩, ⟨false, 1656540987970776370⟩⟩,
  ⟨⟨false, 1668647118087947520⟩, ⟨false, 1668647118089240282⟩⟩, ⟨⟨false, 1680641457114201240⟩, ⟨false, 1680641457115524068⟩⟩,
  ⟨⟨false, 1692522136504156666⟩, ⟨false, 1692522136505509272⟩⟩, ⟨⟨false, 1704287360647270712⟩, ⟨false, 1704287360648652810⟩⟩,
  ⟨⟨false, 1715935407475284854⟩, ⟨false, 1715935407476696146⟩⟩, ⟨⟨false, 1727464628993564816⟩, ⟨false, 1727464628995005012⟩⟩,
  ⟨⟨false, 1738873451735186680⟩, ⟨false, 1738873451736655472⟩⟩, ⟨⟨false, 1750160377137996662⟩, ⟨false, 1750160377139493746⟩⟩,
  ⟨⟨false, 1761323981844981826⟩, ⟨false, 1761323981846506896⟩⟩, ⟨⟨false, 1772362917928397106⟩, ⟨false, 1772362917929949844⟩⟩,
  ⟨⟨false, 1783275913038200314⟩, ⟨false, 1783275913039780406⟩⟩, ⟨⟨false, 1794061770475451116⟩, ⟨false, 1794061770477058246⟩⟩,
  ⟨⟨false, 1804719369191431768⟩, ⟨false, 1804719369193065612⟩⟩, ⟨⟨false, 1815247663713347030⟩, ⟨false, 1815247663715007264⟩⟩
]

def n4TwoPhiChunk6 : List DInterval := [
  ⟨⟨false, 1825645683997557482⟩, ⟨false, 1825645683999243782⟩⟩, ⟨⟨false, 1835912535211394718⟩, ⟨false, 1835912535213106752⟩⟩,
  ⟨⟨false, 1846047397444698010⟩, ⟨false, 1846047397446435448⟩⟩, ⟨⟨false, 1856049525352300310⟩, ⟨false, 1856049525354062820⟩⟩,
  ⟨⟨false, 1865918247728776396⟩, ⟨false, 1865918247730563644⟩⟩, ⟨⟨false, 1875652967016847666⟩, ⟨false, 1875652967018659314⟩⟩,
  ⟨⟨false, 1885253158750916344⟩, ⟨false, 1885253158752752056⟩⟩, ⟨⟨false, 1894718370937276596⟩, ⟨false, 1894718370939136036⟩⟩,
  ⟨⟨false, 1904048223372621104⟩, ⟨false, 1904048223374503926⟩⟩, ⟨⟨false, 1913242406902529044⟩, ⟨false, 1913242406904434916⟩⟩,
  ⟨⟨false, 1922300682621685046⟩, ⟨false, 1922300682623613624⟩⟩, ⟨⟨false, 1931222881017638266⟩, ⟨false, 1931222881019589206⟩⟩,
  ⟨⟨false, 1940008901059966618⟩, ⟨false, 1940008901061939582⟩⟩, ⟨⟨false, 1948658709236762948⟩, ⟨false, 1948658709238757594⟩⟩,
  ⟨⟨false, 1957172338540407716⟩, ⟨false, 1957172338542423702⟩⟩, ⟨⟨false, 1965549887404636414⟩, ⟨false, 1965549887406673402⟩⟩,
  ⟨⟨false, 1973791518594949692⟩, ⟨false, 1973791518597007338⟩⟩, ⟨⟨false, 1981897458054449634⟩, ⟨false, 1981897458056527598⟩⟩,
  ⟨⟨false, 1989867993707217094⟩, ⟨false, 1989867993709315038⟩⟩, ⟨⟨false, 1997703474221372368⟩, ⟨false, 1997703474223489954⟩⟩,
  ⟨⟨false, 2005404307733984824⟩, ⟨false, 2005404307736121710⟩⟩, ⟨⟨false, 2012970960540016192⟩, ⟨false, 2012970960542172046⟩⟩,
  ⟨⟨false, 2020403955747497656⟩, ⟨false, 2020403955749672142⟩⟩, ⟨⟨false, 2027703871901151832⟩, ⟨false, 2027703871903344614⟩⟩,
  ⟨⟨false, 2034871341576678266⟩, ⟨false, 2034871341578889016⟩⟩, ⟨⟨false, 2041907049947924284⟩, ⟨false, 2041907049950152670⟩⟩,
  ⟨⟨false, 2048811733329162708⟩, ⟨false, 2048811733331408400⟩⟩, ⟨⟨false, 2055586177694693754⟩, ⟨false, 2055586177696956430⟩⟩,
  ⟨⟨false, 2062231217177980526⟩, ⟨false, 2062231217180259856⟩⟩, ⟨⟨false, 2068747732552516146⟩, ⟨false, 2068747732554811810⟩⟩
]

def n4TwoPhiChunk7 : List DInterval := [
  ⟨⟨false, 2075136649696605540⟩, ⟨false, 2075136649698917222⟩⟩, ⟨⟨false, 2081398938044226580⟩, ⟨false, 2081398938046553958⟩⟩,
  ⟨⟨false, 2087535609024113560⟩, ⟨false, 2087535609026456320⟩⟩, ⟨⟨false, 2093547714489181164⟩, ⟨false, 2093547714491538996⟩⟩,
  ⟨⟨false, 2099436345138379070⟩, ⟨false, 2099436345140751660⟩⟩, ⟨⟨false, 2105202628933036380⟩, ⟨false, 2105202628935423424⟩⟩,
  ⟨⟨false, 2110847729509721310⟩, ⟨false, 2110847729512122506⟩⟩, ⟨⟨false, 2116372844591604976⟩, ⟨false, 2116372844594020020⟩⟩,
  ⟨⟨false, 2121779204400278974⟩, ⟨false, 2121779204402707568⟩⟩, ⟨⟨false, 2127068070069934878⟩, ⟨false, 2127068070072376732⟩⟩,
  ⟨⟨false, 2132240732065769720⟩, ⟨false, 2132240732068224540⟩⟩, ⟨⟨false, 2137298508608435414⟩, ⟨false, 2137298508610902910⟩⟩,
  ⟨⟨false, 2142242744106301752⟩, ⟨false, 2142242744108781642⟩⟩, ⟨⟨false, 2147074807597252494⟩, ⟨false, 2147074807599744496⟩⟩,
  ⟨⟨false, 2151796091201681998⟩, ⟨false, 2151796091204185836⟩⟩, ⟨⟨false, 2156408008588306240⟩, ⟨false, 2156408008590821638⟩⟩,
  ⟨⟨false, 2160911993454346898⟩, ⟨false, 2160911993456873588⟩⟩, ⟨⟨false, 2165309498021590666⟩, ⟨false, 2165309498024128376⟩⟩,
  ⟨⟨false, 2169601991549768118⟩, ⟨false, 2169601991552316588⟩⟩
]


private theorem computeN4TwoPhiChunk0_eq :
    buildListRangeAux gaussTwoPhiFineChecked 30 0 = n4TwoPhiChunk0 := by
  prawitz_kernel_eq_rfl

private theorem computeN4TwoPhiChunk1_eq :
    buildListRangeAux gaussTwoPhiFineChecked 30 30 = n4TwoPhiChunk1 := by
  prawitz_kernel_eq_rfl

private theorem computeN4TwoPhiChunk2_eq :
    buildListRangeAux gaussTwoPhiFineChecked 30 60 = n4TwoPhiChunk2 := by
  prawitz_kernel_eq_rfl

private theorem computeN4TwoPhiChunk3_eq :
    buildListRangeAux gaussTwoPhiFineChecked 30 90 = n4TwoPhiChunk3 := by
  prawitz_kernel_eq_rfl

private theorem computeN4TwoPhiChunk4_eq :
    buildListRangeAux gaussTwoPhiFineChecked 30 120 = n4TwoPhiChunk4 := by
  prawitz_kernel_eq_rfl

private theorem computeN4TwoPhiChunk5_eq :
    buildListRangeAux gaussTwoPhiFineChecked 30 150 = n4TwoPhiChunk5 := by
  prawitz_kernel_eq_rfl

private theorem computeN4TwoPhiChunk6_eq :
    buildListRangeAux gaussTwoPhiFineChecked 30 180 = n4TwoPhiChunk6 := by
  prawitz_kernel_eq_rfl

private theorem computeN4TwoPhiChunk7_eq :
    buildListRangeAux gaussTwoPhiFineChecked 19 210 = n4TwoPhiChunk7 := by
  prawitz_kernel_eq_rfl


def n4TwoPhiFineList : List DInterval :=
  n4TwoPhiChunk0 ++ n4TwoPhiChunk1 ++ n4TwoPhiChunk2 ++ n4TwoPhiChunk3 ++
  n4TwoPhiChunk4 ++ n4TwoPhiChunk5 ++ n4TwoPhiChunk6 ++ n4TwoPhiChunk7

theorem computeN4TwoPhiFineList_eq : computeN4TwoPhiFineList = n4TwoPhiFineList := by
  unfold computeN4TwoPhiFineList n4TwoPhiFineList
  have h01 := buildListRangeAux_add gaussTwoPhiFineChecked 30 30 0
  rw [computeN4TwoPhiChunk0_eq, computeN4TwoPhiChunk1_eq] at h01
  have h02 := buildListRangeAux_add gaussTwoPhiFineChecked 60 30 0
  rw [h01, computeN4TwoPhiChunk2_eq] at h02
  have h03 := buildListRangeAux_add gaussTwoPhiFineChecked 90 30 0
  rw [h02, computeN4TwoPhiChunk3_eq] at h03
  have h04 := buildListRangeAux_add gaussTwoPhiFineChecked 120 30 0
  rw [h03, computeN4TwoPhiChunk4_eq] at h04
  have h05 := buildListRangeAux_add gaussTwoPhiFineChecked 150 30 0
  rw [h04, computeN4TwoPhiChunk5_eq] at h05
  have h06 := buildListRangeAux_add gaussTwoPhiFineChecked 180 30 0
  rw [h05, computeN4TwoPhiChunk6_eq] at h06
  have h07 := buildListRangeAux_add gaussTwoPhiFineChecked 210 19 0
  rw [h06, computeN4TwoPhiChunk7_eq] at h07
  simpa [List.append_assoc] using h07

def n4NodeChunk00 : List N4NodeConst := [
  ⟨⟨⟨false, 6755399441055744⟩, ⟨false, 6755399441055744⟩⟩, ⟨false, 733977195535584929⟩, ⟨false, 2954870390784⟩,
   ⟨⟨⟨true, 12707124022571182⟩, ⟨true, 12707124022571142⟩⟩, ⟨⟨false, 733867190004673510⟩, ⟨false, 733867190004674670⟩⟩⟩, ⟨⟨⟨false, 1152921195369215484⟩, ⟨false, 1152921195369215491⟩⟩, ⟨⟨true, 844424854634502⟩, ⟨true, 844424854634494⟩⟩⟩,
   ⟨false, 38654705664⟩, ⟨false, 113246208⟩, ⟨false, 56623104⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 20266198323167232⟩, ⟨false, 20266198323167232⟩⟩, ⟨false, 244671036950611897⟩, ⟨false, 8955431834966⟩,
   ⟨⟨⟨true, 12720233864700068⟩, ⟨true, 12720233864700053⟩⟩, ⟨⟨false, 244340156284052019⟩, ⟨false, 244340156284052153⟩⟩⟩, ⟨⟨⟨false, 1152918721469158908⟩, ⟨false, 1152918721469158915⟩⟩, ⟨⟨true, 2533272751964656⟩, ⟨true, 2533272751964648⟩⟩⟩,
   ⟨false, 1043677052928⟩, ⟨false, 9172942848⟩, ⟨false, 4586471424⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 33776997205278720⟩, ⟨false, 33776997205278720⟩⟩, ⟨false, 146816662888487654⟩, ⟨false, 15091016313515⟩,
   ⟨⟨⟨true, 12728772050759827⟩, ⟨true, 12728772050759817⟩⟩, ⟨⟨false, 146263839905123536⟩, ⟨false, 146263839905123588⟩⟩⟩, ⟨⟨⟨false, 1152913773674354169⟩, ⟨false, 1152913773674354176⟩⟩, ⟨⟨true, 4222115213482172⟩, ⟨true, 4222115213482164⟩⟩⟩,
   ⟨false, 4831838208000⟩, ⟨false, 70778880000⟩, ⟨false, 35389440000⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 47287796087390208⟩, ⟨false, 47287796087390208⟩⟩, ⟨false, 104883733645377491⟩, ⟨false, 21360013213696⟩,
   ⟨⟨⟨true, 12732647948093860⟩, ⟨true, 12732647948093852⟩⟩, ⟨⟨false, 104108007663312748⟩, ⟨false, 104108007663312776⟩⟩⟩, ⟨⟨⟨false, 1152906351995418079⟩, ⟨false, 1152906351995418086⟩⟩, ⟨⟨true, 5910948615324918⟩, ⟨true, 5910948615324910⟩⟩⟩,
   ⟨false, 13258564042752⟩, ⟨false, 271904145408⟩, ⟨false, 135952072704⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 60798594969501696⟩, ⟨false, 60798594969501696⟩⟩, ⟨false, 81591103510599487⟩, ⟨false, 27760811922774⟩,
   ⟨⟨⟨true, 12731773868687814⟩, ⟨true, 12731773868687807⟩⟩, ⟨⟨false, 80591625534133226⟩, ⟨false, 80591625534133245⟩⟩⟩, ⟨⟨⟨false, 1152896456448275833⟩, ⟨false, 1152896456448275840⟩⟩, ⟨⟨true, 7599769333650202⟩, ⟨true, 7599769333650194⟩⟩⟩,
   ⟨false, 28179280429056⟩, ⟨false, 743008370688⟩, ⟨false, 371504185344⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 74309393851613184⟩, ⟨false, 74309393851613184⟩⟩, ⟨false, 66771189868729261⟩, ⟨false, 34291801828011⟩,
   ⟨⟨⟨true, 12726065343125314⟩, ⟨true, 12726065343125308⟩⟩, ⟨⟨false, 65547227686366686⟩, ⟨false, 65547227686366700⟩⟩⟩, ⟨⟨⟨false, 1152884087054160967⟩, ⟨false, 1152884087054160974⟩⟩, ⟨⟨true, 9288573744642548⟩, ⟨true, 9288573744642540⟩⟩⟩,
   ⟨false, 51449413238784⟩, ⟨false, 1658037731328⟩, ⟨false, 829018865664⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 87820192733724672⟩, ⟨false, 87820192733724672⟩⟩, ⟨false, 56513386204650429⟩, ⟨false, 40951372316672⟩,
   ⟨⟨⟨true, 12715441391058108⟩, ⟨true, 12715441391058102⟩⟩, ⟨⟨false, 55064329384334994⟩, ⟨false, 55064329384335004⟩⟩⟩, ⟨⟨⟨false, 1152869243839615315⟩, ⟨false, 1152869243839615322⟩⟩, ⟨⟨true, 10977358224521471⟩, ⟨true, 10977358224521463⟩⟩⟩,
   ⟨false, 84924388343808⟩, ⟨false, 3234424946688⟩, ⟨false, 1617212473344⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 101330991615836160⟩, ⟨false, 101330991615836160⟩⟩, ⟨false, 48992744702246072⟩, ⟨false, 47737912776022⟩,
   ⟨⟨⟨true, 12699824787523273⟩, ⟨true, 12699824787523267⟩⟩, ⟨⟨false, 47318109470113753⟩, ⟨false, 47318109470113762⟩⟩⟩, ⟨⟨⟨false, 1152851926836488957⟩, ⟨false, 1152851926836488964⟩⟩, ⟨⟨true, 12666119149549254⟩, ⟨true, 12666119149549246⟩⟩⟩,
   ⟨false, 130459631616000⟩, ⟨false, 5733089280000⟩, ⟨false, 2866544640000⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 114841790497947648⟩, ⟨false, 114841790497947648⟩⟩, ⟨false, 43243118183243546⟩, ⟨false, 54649812593323⟩,
   ⟨⟨⟨true, 12679142324447507⟩, ⟨true, 12679142324447502⟩⟩, ⟨⟨false, 41342552172384953⟩, ⟨false, 41342552172384960⟩⟩⟩, ⟨⟨⟨false, 1152832136081940142⟩, ⟨false, 1152832136081940149⟩⟩, ⟨⟨true, 14354852896038724⟩, ⟨true, 14354852896038716⟩⟩⟩,
   ⟨false, 189910568927232⟩, ⟨false, 9458436538368⟩, ⟨false, 4729218269184⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 128352589380059136⟩, ⟨false, 128352589380059136⟩⟩, ⟨false, 38705159767241487⟩, ⟨false, 61685461155840⟩,
   ⟨⟨⟨true, 12653325066687553⟩, ⟨true, 12653325066687549⟩⟩, ⟨⟨false, 36578446623174484⟩, ⟨false, 36578446623174492⟩⟩⟩, ⟨⟨⟨false, 1152809871618435215⟩, ⟨false, 1152809871618435222⟩⟩, ⟨⟨true, 16043555840361025⟩, ⟨true, 16043555840361017⟩⟩⟩,
   ⟨false, 265132626149376⟩, ⟨false, 14758359072768⟩, ⟨false, 7379179536384⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 141863388262170624⟩, ⟨false, 141863388262170624⟩⟩, ⟨false, 35032608438878069⟩, ⟨false, 68843247850838⟩,
   ⟨⟨⟨true, 12622308601966203⟩, ⟨true, 12622308601966198⟩⟩, ⟨⟨false, 32679672268682253⟩, ⟨false, 32679672268682259⟩⟩⟩, ⟨⟨⟨false, 1152785133493748524⟩, ⟨false, 1152785133493748531⟩⟩, ⟨⟨true, 17732224358953398⟩, ⟨true, 17732224358953390⟩⟩⟩,
   ⟨false, 357981229154304⟩, ⟨false, 22024235778048⟩, ⟨false, 11012117889024⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 155374187144282112⟩, ⟨false, 155374187144282112⟩⟩, ⟨false, 31999643013519128⟩, ⟨false, 76121562065579⟩,
   ⟨⟨⟨true, 12586033284075275⟩, ⟨true, 12586033284075270⟩⟩, ⟨⟨false, 29420552665862890⟩, ⟨false, 29420552665862896⟩⟩⟩, ⟨⟨⟨false, 1152757921760962315⟩, ⟨false, 1152757921760962322⟩⟩, ⟨⟨true, 19420854828326950⟩, ⟨true, 19420854828326942⟩⟩⟩,
   ⟨false, 470311803813888⟩, ⟨false, 31690932092928⟩, ⟨false, 15845466046464⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 168884986026393600⟩, ⟨false, 168884986026393600⟩⟩, ⟨false, 29452706198361812⟩, ⟨false, 83518793187328⟩,
   ⟨⟨⟨true, 12544444468730260⟩, ⟨true, 12544444468730256⟩⟩, ⟨⟨false, 26647679361962501⟩, ⟨false, 26647679361962506⟩⟩⟩, ⟨⟨⟨false, 1152728236478466623⟩, ⟨false, 1152728236478466630⟩⟩, ⟨⟨true, 21109443625074437⟩, ⟨true, 21109443625074429⟩⟩⟩,
   ⟨false, 603979776000000⟩, ⟨false, 44236800000000⟩, ⟨false, 22118400000000⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 182395784908505088⟩, ⟨false, 182395784908505088⟩⟩, ⟨false, 27283740181021465⟩, ⟨false, 91033330603350⟩,
   ⟨⟨⟨true, 12497492741476102⟩, ⟨true, 12497492741476099⟩⟩, ⟨⟨false, 24253147289418674⟩, ⟨false, 24253147289418678⟩⟩⟩, ⟨⟨⟨false, 1152696077709959141⟩, ⟨false, 1152696077709959148⟩⟩, ⟨⟨true, 22797987125878030⟩, ⟨true, 22797987125878022⟩⟩⟩,
   ⟨false, 760840571584512⟩, ⟨false, 60183678025728⟩, ⟨false, 30091839012864⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 195906583790616576⟩, ⟨false, 195906583790616576⟩⟩, ⟨false, 25414497146183030⟩, ⟨false, 98663563700907⟩,
   ⟨⟨⟨true, 12445134137059687⟩, ⟨true, 12445134137059684⟩⟩, ⟨⟨false, 22158865077073244⟩, ⟨false, 22158865077073248⟩⟩⟩, ⟨⟨⟨false, 1152661445524445090⟩, ⟨false, 1152661445524445097⟩⟩, ⟨⟨true, 24486481707517098⟩, ⟨true, 24486481707517090⟩⟩⟩,
   ⟨false, 942749616439296⟩, ⟨false, 80096891240448⟩, ⟨false, 40048445620224⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 209417382672728064⟩, ⟨false, 209417382672728064⟩⟩, ⟨false, 23786923139951938⟩, ⟨false, 106407881867264⟩,
   ⟨⟨⟨true, 12387330349702070⟩, ⟨true, 12387330349702066⟩⟩, ⟨⟨false, 20306938697729170⟩, ⟨false, 20306938697729174⟩⟩⟩, ⟨⟨⟨false, 1152624339996237062⟩, ⟨false, 1152624339996237069⟩⟩, ⟨⟨true, 26174923746875979⟩, ⟨true, 26174923746875971⟩⟩⟩,
   ⟨false, 1151562336436224⟩, ⟨false, 104585251258368⟩, ⟨false, 52292625629184⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩
]

def n4NodeChunk01 : List N4NodeConst := [
  ⟨⟨⟨false, 222928181554839552⟩, ⟨false, 222928181554839552⟩⟩, ⟨false, 22357038710200205⟩, ⟨false, 114264674489686⟩,
   ⟨⟨⟨true, 12324048933722242⟩, ⟨true, 12324048933722237⟩⟩, ⟨⟨false, 18653551880770855⟩, ⟨false, 18653551880770860⟩⟩⟩, ⟨⟨⟨false, 1152584761204954870⟩, ⟨false, 1152584761204954877⟩⟩, ⟨⟨true, 27863309620951752⟩, ⟨true, 27863309620951744⟩⟩⟩,
   ⟨false, 1389134157447168⟩, ⟨false, 134301056237568⟩, ⟨false, 67150528118784⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 236438980436951040⟩, ⟨false, 236438980436951040⟩⟩, ⟨false, 21090917612552857⟩, ⟨false, 122232330955435⟩,
   ⟨⟨⟨true, 12255263493984261⟩, ⟨true, 12255263493984257⟩⟩, ⟨⟨false, 17164944579942804⟩, ⟨false, 17164944579942808⟩⟩⟩, ⟨⟨⟨false, 1152542709235525372⟩, ⟨false, 1152542709235525379⟩⟩, ⟨⟨true, 29551635706862016⟩, ⟨true, 29551635706862008⟩⟩⟩,
   ⟨false, 1657320505344000⟩, ⟨false, 169940090880000⟩, ⟨false, 84970045440000⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 249949779319062528⟩, ⟨false, 249949779319062528⟩⟩, ⟨false, 19961969719379496⟩, ⟨false, 130309240651776⟩,
   ⟨⟨⟨true, 12180953865660795⟩, ⟨true, 12180953865660792⟩⟩, ⟨⟨false, 15814695634126714⟩, ⟨false, 15814695634126717⟩⟩⟩, ⟨⟨⟨false, 1152498184178182288⟩, ⟨false, 1152498184178182295⟩⟩, ⟨⟨true, 31239898381852661⟩, ⟨true, 31239898381852653⟩⟩⟩,
   ⟨false, 1957976805998592⟩, ⟨false, 212241626431488⟩, ⟨false, 106120813215744⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 263460578201174016⟩, ⟨false, 263460578201174016⟩⟩, ⟨false, 18949059956390089⟩, ⟨false, 138493792965974⟩,
   ⟨⟨⟨true, 12101106282828545⟩, ⟨true, 12101106282828541⟩⟩, ⟨⟨false, 14581841446214993⟩, ⟨false, 14581841446214997⟩⟩⟩, ⟨⟨⟨false, 1152451186128466010⟩, ⟨false, 1152451186128466017⟩⟩, ⟨⟨true, 32928094023305641⟩, ⟨true, 32928094023305633⟩⟩⟩,
   ⟨false, 2292958485282816⟩, ⟨false, 261988420681728⟩, ⟨false, 130994210340864⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 276971377083285504⟩, ⟨false, 276971377083285504⟩⟩, ⟨false, 18035177794027509⟩, ⟨false, 146784377285291⟩,
   ⟨⟨⟨true, 12015713535434565⟩, ⟨true, 12015713535434561⟩⟩, ⟨⟨false, 13449545207796319⟩, ⟨false, 13449545207796323⟩⟩⟩, ⟨⟨⟨false, 1152401715187223393⟩, ⟨false, 1152401715187223400⟩⟩, ⟨⟨true, 34616219008746750⟩, ⟨true, 34616219008746742⟩⟩⟩,
   ⟨false, 2664120969068544⟩, ⟨false, 320006717964288⟩, ⟨false, 160003358982144⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 290482175965396992⟩, ⟨false, 290482175965396992⟩⟩, ⟨false, 17206478043289004⟩, ⟨false, 155179382996992⟩,
   ⟨⟨⟨true, 11924775114197073⟩, ⟨true, 11924775114197067⟩⟩, ⟨⟨false, 12404137419829414⟩, ⟨false, 12404137419829417⟩⟩⟩, ⟨⟨⟨false, 1152349771460607543⟩, ⟨false, 1152349771460607550⟩⟩, ⟨⟨true, 36304269715853391⟩, ⟨true, 36304269715853383⟩⟩⟩,
   ⟨false, 3073319683227648⟩, ⟨false, 387166249156608⟩, ⟨false, 193583124578304⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 303992974847508480⟩, ⟨false, 303992974847508480⟩⟩, ⟨false, 16451577439071340⟩, ⟨false, 163677199488342⟩,
   ⟨⟨⟨true, 11828297343029988⟩, ⟨true, 11828297343029984⟩⟩, ⟨⟨false, 11434412192965180⟩, ⟨false, 11434412192965183⟩⟩⟩, ⟨⟨⟨false, 1152295355060077584⟩, ⟨false, 1152295355060077591⟩⟩, ⟨⟨true, 37992242522462353⟩, ⟨true, 37992242522462345⟩⟩⟩,
   ⟨false, 3522410053632000⟩, ⟨false, 464380231680000⟩, ⟨false, 232190115840000⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 317503773729619968⟩, ⟨false, 317503773729619968⟩⟩, ⟨false, 15761030819037215⟩, ⟨false, 172276216146603⟩,
   ⟨⟨⟨true, 11726293498607024⟩, ⟨true, 11726293498607019⟩⟩, ⟨⟨false, 10531103136099602⟩, ⟨false, 10531103136099605⟩⟩⟩, ⟨⟨⟨false, 1152238466102398425⟩, ⟨false, 1152238466102398432⟩⟩, ⟨⟨true, 39680133806577580⟩, ⟨true, 39680133806577572⟩⟩⟩,
   ⟨false, 4013247506153472⟩, ⟨false, 552605369499648⟩, ⟨false, 276302684749824⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 331014572611731456⟩, ⟨false, 331014572611731456⟩⟩, ⟨false, 15126935585020504⟩, ⟨false, 180974822359040⟩,
   ⟨⟨⟨true, 11618783916708611⟩, ⟨true, 11618783916708606⟩⟩, ⟨⟨false, 9686487520778230⟩, ⟨false, 9686487520778233⟩⟩⟩, ⟨⟨⟨false, 1152179104709640502⟩, ⟨false, 1152179104709640509⟩⟩, ⟨⟨true, 41367939946377946⟩, ⟨true, 41367939946377938⟩⟩⟩,
   ⟨false, 4547687466663936⟩, ⟨false, 652841853124608⟩, ⟨false, 326420926562304⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 344525371493842944⟩, ⟨false, 344525371493842944⟩⟩, ⟨false, 14542629232178023⟩, ⟨false, 189771407512918⟩,
   ⟨⟨⟨true, 11505796085023310⟩, ⟨true, 11505796085023305⟩⟩, ⟨⟨false, 8894083507279463⟩, ⟨false, 8894083507279465⟩⟩⟩, ⟨⟨⟨false, 1152117271009179524⟩, ⟨false, 1152117271009179531⟩⟩, ⟨⟨true, 43055657320225023⟩, ⟨true, 43055657320225015⟩⟩⟩,
   ⟨false, 5127585361035264⟩, ⟨false, 766133359607808⟩, ⟨false, 383066679803904⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 358036170375954432⟩, ⟨false, 358036170375954432⟩⟩, ⟨false, 14002455361974284⟩, ⟨false, 198664360995499⟩,
   ⟨⟨⟨true, 11387364722104457⟩, ⟨true, 11387364722104453⟩⟩, ⟨⟨false, 8148415849099276⟩, ⟨false, 8148415849099279⟩⟩⟩, ⟨⟨⟨false, 1152052965133696194⟩, ⟨false, 1152052965133696201⟩⟩, ⟨⟨true, 44743282306670855⟩, ⟨true, 44743282306670847⟩⟩⟩,
   ⟨false, 5754796615139328⟩, ⟨false, 893567052546048⟩, ⟨false, 446783526273024⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 371546969258065920⟩, ⟨false, 371546969258065920⟩⟩, ⟨false, 13501580746769367⟩, ⟨false, 207652072194048⟩,
   ⟨⟨⟨true, 11263531842212609⟩, ⟨true, 11263531842212605⟩⟩, ⟨⟨false, 7444832644257045⟩, ⟨false, 7444832644257048⟩⟩⟩, ⟨⟨⟨false, 1151986187221175927⟩, ⟨false, 1151986187221175934⟩⟩, ⟨⟨true, 46430811284465727⟩, ⟨true, 46430811284465719⟩⟩⟩,
   ⟨false, 6431176654848000⟩, ⟨false, 1036273582080000⟩, ⟨false, 518136791040000⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 385057768140177408⟩, ⟨false, 385057768140177408⟩⟩, ⟨false, 13035850907036665⟩, ⟨false, 216732930495830⟩,
   ⟨⟨⟨true, 11134346805804857⟩, ⟨true, 11134346805804853⟩⟩, ⟨⟨false, 6779360595111529⟩, ⟨false, 6779360595111532⟩⟩⟩, ⟨⟨⟨false, 1151916937414908551⟩, ⟨false, 1151916937414908558⟩⟩, ⟨⟨true, 48118240632565939⟩, ⟨true, 48118240632565931⟩⟩⟩,
   ⟨false, 7158580906033152⟩, ⟨false, 1195427084894208⟩, ⟨false, 597713542447104⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 398568567022288896⟩, ⟨false, 398568567022288896⟩⟩, ⟨false, 12601675062635059⟩, ⟨false, 225905325288107⟩,
   ⟨⟨⟨true, 10999866355463140⟩, ⟨true, 10999866355463136⟩⟩, ⟨⟨false, 6148589638786123⟩, ⟨false, 6148589638786125⟩⟩⟩, ⟨⟨⟨false, 1151845215863488005⟩, ⟨false, 1151845215863488012⟩⟩, ⟨⟨true, 49805566730141568⟩, ⟨true, 49805566730141560⟩⟩⟩,
   ⟨false, 7938864794566656⟩, ⟨false, 1372245184217088⟩, ⟨false, 686122592108544⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 412079365904400384⟩, ⟨false, 412079365904400384⟩⟩, ⟨false, 12195933716564042⟩, ⟨false, 235167645958144⟩,
   ⟨⟨⟨true, 10860154637085259⟩, ⟨true, 10860154637085255⟩⟩, ⟨⟨false, 5549580207314680⟩, ⟨false, 5549580207314683⟩⟩⟩, ⟨⟨⟨false, 1151771022720812013⟩, ⟨false, 1151771022720812020⟩⟩, ⟨⟨true, 51492785956584247⟩, ⟨true, 51492785956584239⟩⟩⟩,
   ⟨false, 8773883746320384⟩, ⟨false, 1567988989820928⟩, ⟨false, 783994494910464⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 425590164786511872⟩, ⟨false, 425590164786511872⟩⟩, ⟨false, 11815903841773097⟩, ⟨false, 244518281893206⟩,
   ⟨⟨⟨true, 10715283206194344⟩, ⟨true, 10715283206194340⟩⟩, ⟨⟨false, 4979788088772145⟩, ⟨false, 4979788088772147⟩⟩⟩, ⟨⟨⟨false, 1151694358146081762⟩, ⟨false, 1151694358146081769⟩⟩, ⟨⟨true, 53179894691514928⟩, ⟨true, 53179894691514920⟩⟩⟩,
   ⟨false, 9665493187166208⟩, ⟨false, 1783963098021888⟩, ⟨false, 891981549010944⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩
]

def n4NodeChunk02 : List N4NodeConst := [
  ⟨⟨⟨false, 439100963668623360⟩, ⟨false, 439100963668623360⟩⟩, ⟨false, 11459197879610396⟩, ⟨false, 253955622480555⟩,
   ⟨⟨⟨true, 10565331019254933⟩, ⟨true, 10565331019254930⟩⟩, ⟨⟨false, 4437003098673253⟩, ⟨false, 4437003098673256⟩⟩⟩, ⟨⟨⟨false, 1151615222303801551⟩, ⟨false, 1151615222303801558⟩⟩, ⟨⟨true, 54866889314791651⟩, ⟨true, 54866889314791643⟩⟩⟩,
   ⟨false, 10615548542976000⟩, ⟨false, 2021515591680000⟩, ⟨false, 1010757795840000⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 452611762550734848⟩, ⟨false, 452611762550734848⟩⟩, ⟨false, 11123713663907095⟩, ⟨false, 263478057107456⟩,
   ⟨⟨⟨true, 10410384409916530⟩, ⟨true, 10410384409916527⟩⟩, ⟨⟨false, 3919298676339846⟩, ⟨false, 3919298676339848⟩⟩⟩, ⟨⟨⟨false, 1151533615363778446⟩, ⟨false, 1151533615363778453⟩⟩, ⟨⟨true, 56553766206517315⟩, ⟨true, 56553766206517307⟩⟩⟩,
   ⟨false, 11625905239621632⟩, ⟨false, 2282038040199168⟩, ⟨false, 1141019020099584⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 466122561432846336⟩, ⟨false, 466122561432846336⟩⟩, ⟨false, 10807593053910926⟩, ⟨false, 273083975161174⟩,
   ⟨⟨⟨true, 10250537050138451⟩, ⟨true, 10250537050138448⟩⟩, ⟨⟨false, 3424990190158584⟩, ⟨false, 3424990190158587⟩⟩⟩, ⟨⟨⟨false, 1151449537501121913⟩, ⟨false, 1151449537501121920⟩⟩, ⟨⟨true, 58240521747047442⟩, ⟨true, 58240521747047434⟩⟩⟩,
   ⟨false, 12698418702974976⟩, ⟨false, 2566965499527168⟩, ⟨false, 1283482749763584⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 479633360314957824⟩, ⟨false, 479633360314957824⟩⟩, ⟨false, 10509187558840434⟩, ⟨false, 282771766028971⟩,
   ⟨⟨⟨true, 10085889896182920⟩, ⟨true, 10085889896182917⟩⟩, ⟨⟨false, 2952600235209852⟩, ⟨false, 2952600235209854⟩⟩⟩, ⟨⟨⟨false, 1151362988896243439⟩, ⟨false, 1151362988896243446⟩⟩, ⟨⟨true, 59927152316997946⟩, ⟨true, 59927152316997938⟩⟩⟩,
   ⟨false, 13834944358907904⟩, ⟨false, 2877776512155648⟩, ⟨false, 1438888256077824⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 493144159197069312⟩, ⟨false, 493144159197069312⟩⟩, ⟨false, 10227029613208037⟩, ⟨false, 292539819098112⟩,
   ⟨⟨⟨true, 9916551119496520⟩, ⟨true, 9916551119496517⟩⟩, ⟨⟨false, 2500829583127618⟩, ⟨false, 2500829583127621⟩⟩⟩, ⟨⟨⟨false, 1151273969734856150⟩, ⟨false, 1151273969734856157⟩⟩, ⟨⟨true, 61613654297252899⟩, ⟨true, 61613654297252891⟩⟩⟩,
   ⟨false, 15037337633292288⟩, ⟨false, 3215993107120128⟩, ⟨false, 1607996553560064⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 506654958079180800⟩, ⟨false, 506654958079180800⟩⟩, ⟨false, 9959808448110193⟩, ⟨false, 302386523755862⟩,
   ⟨⟨⟨true, 9742636022533363⟩, ⟨true, 9742636022533359⟩⟩, ⟨⟨false, 2068532730096763⟩, ⟨false, 2068532730096765⟩⟩⟩, ⟨⟨⟨false, 1151182480207974409⟩, ⟨false, 1151182480207974416⟩⟩, ⟨⟨true, 63300024068972295⟩, ⟨true, 63300024068972287⟩⟩⟩,
   ⟨false, 16307453952000000⟩, ⟨false, 3583180800000000⟩, ⟨false, 1791590400000000⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 520165756961292288⟩, ⟨false, 520165756961292288⟩⟩, ⟨false, 9706349722859209⟩, ⟨false, 312310269389483⟩,
   ⟨⟨⟨true, 9564266939606484⟩, ⟨true, 9564266939606479⟩⟩, ⟨⟨false, 1654697208071151⟩, ⟨false, 1654697208071154⟩⟩⟩, ⟨⟨⟨false, 1151088520511913410⟩, ⟨false, 1151088520511913417⟩⟩, ⟨⟨true, 64986258013599818⟩, ⟨true, 64986258013599810⟩⟩⟩,
   ⟨false, 17647148740902912⟩, ⟨false, 3980948592918528⟩, ⟨false, 1990474296459264⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 533676555843403776⟩, ⟨false, 533676555843403776⟩⟩, ⟨false, 9465598250574130⟩, ⟨false, 322309445386240⟩,
   ⟨⟨⟨true, 9381573122887004⟩, ⟨true, 9381573122887001⟩⟩, ⟨⟨false, 1258425993531508⟩, ⟨false, 1258425993531510⟩⟩⟩, ⟨⟨⟨false, 1150992090848288749⟩, ⟨false, 1150992090848288756⟩⟩, ⟨⟨true, 66672352512870606⟩, ⟨true, 66672352512870598⟩⟩⟩,
   ⟨false, 19058277425872896⟩, ⟨false, 4410948974542848⟩, ⟨false, 2205474487271424⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 547187354725515264⟩, ⟨false, 547187354725515264⟩⟩, ⟨false, 9236603282976721⟩, ⟨false, 332382441133398⟩,
   ⟨⟨⟨true, 9194690613703406⟩, ⟨true, 9194690613703402⟩⟩, ⟨⟨false, 878922479727440⟩, ⟨false, 878922479727443⟩⟩⟩, ⟨⟨⟨false, 1150893191424016001⟩, ⟨false, 1150893191424016008⟩⟩, ⟨⟨true, 68358303948819012⟩, ⟨true, 68358303948819004⟩⟩⟩,
   ⟨false, 20542695432781824⟩, ⟨false, 4874877920083968⟩, ⟨false, 2437438960041984⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 560698153607626752⟩, ⟨false, 560698153607626752⟩⟩, ⟨false, 9018505922724084⟩, ⟨false, 342527646018219⟩,
   ⟨⟨⟨true, 9003762099325844⟩, ⟨true, 9003762099325840⟩⟩, ⟨⟨false, 515477581425336⟩, ⟨false, 515477581425339⟩⟩⟩, ⟨⟨⟨false, 1150791822451310272⟩, ⟨false, 1150791822451310279⟩⟩, ⟨⟨true, 70044108703786371⟩, ⟨true, 70044108703786363⟩⟩⟩,
   ⟨false, 22102258187501568⟩, ⟨false, 5374474891296768⟩, ⟨false, 2687237445648384⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 574208952489738240⟩, ⟨false, 574208952489738240⟩⟩, ⟨false, 8810528312864705⟩, ⟨false, 352743449427968⟩,
   ⟨⟨⟨true, 8808936755452597⟩, ⟨true, 8808936755452594⟩⟩, ⟨⟨false, 167458622430014⟩, ⟨false, 167458622430017⟩⟩⟩, ⟨⟨⟨false, 1150687984147685737⟩, ⟨false, 1150687984147685744⟩⟩, ⟨⟨true, 71729763160428761⟩, ⟨true, 71729763160428753⟩⟩⟩,
   ⟨false, 23738821115904000⟩, ⟨false, 5911522836480000⟩, ⟨false, 2955761418240000⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 587719751371849728⟩, ⟨false, 587719751371849728⟩⟩, ⟨false, 8611964317447334⟩, ⟨false, 363028240749910⟩,
   ⟨⟨⟨true, 8610370074647557⟩, ⟨true, 8610370074647554⟩⟩, ⟨⟨true, 165700279418641⟩, ⟨true, 165700279418638⟩⟩⟩, ⟨⟨⟨false, 1150581676735955186⟩, ⟨false, 1150581676735955193⟩⟩, ⟨⟨true, 73415263701724766⟩, ⟨true, 73415263701724758⟩⟩⟩,
   ⟨false, 25454239643860992⟩, ⟨false, 6487848190476288⟩, ⟨false, 3243924095238144⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 601230550253961216⟩, ⟨false, 601230550253961216⟩⟩, ⟨false, 8422171458722727⟩, ⟨false, 373380409371307⟩,
   ⟨⟨⟨true, 8408223681008921⟩, ⟨true, 8408223681008918⟩⟩, ⟨⟨true, 484506563674476⟩, ⟨true, 484506563674473⟩⟩⟩, ⟨⟨⟨false, 1150472900444229536⟩, ⟨false, 1150472900444229543⟩⟩, ⟨⟨true, 75100606710983233⟩, ⟨true, 75100606710983225⟩⟩⟩,
   ⟨false, 27250369197244416⟩, ⟨false, 7105320874672128⟩, ⟨false, 3552660437336064⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 614741349136072704⟩, ⟨false, 614741349136072704⟩⟩, ⟨false, 8240563917618970⟩, ⟨false, 383798344679424⟩,
   ⟨⟨⟨true, 8202665131380030⟩, ⟨true, 8202665131380027⟩⟩, ⟨⟨true, 789416507811845⟩, ⟨true, 789416507811843⟩⟩⟩, ⟨⟨⟨false, 1150361655505917346⟩, ⟨false, 1150361655505917353⟩⟩, ⟨⟨true, 76785788571851042⟩, ⟨true, 76785788571851034⟩⟩⟩,
   ⟨false, 29129065201926144⟩, ⟨false, 7765854296997888⟩, ⟨false, 3882927148498944⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 628252148018184192⟩, ⟨false, 628252148018184192⟩⟩, ⟨false, 8066606437430911⟩, ⟨false, 394280436061526⟩,
   ⟨⟨⟨true, 7993867703443365⟩, ⟨true, 7993867703443362⟩⟩, ⟨⟨true, 1080841596278565⟩, ⟨true, 1080841596278562⟩⟩⟩, ⟨⟨⟨false, 1150247942159724313⟩, ⟨false, 1150247942159724320⟩⟩, ⟨⟨true, 78470805668320854⟩, ⟨true, 78470805668320846⟩⟩⟩,
   ⟨false, 31092183083778048⟩, ⟨false, 8471405351927808⟩, ⟨false, 4235702675963904⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 641762946900295680⟩, ⟨false, 641762946900295680⟩⟩, ⟨false, 7899808997619263⟩, ⟨false, 404825072904875⟩,
   ⟨⟨⟨true, 7782010171068126⟩, ⟨true, 7782010171068123⟩⟩, ⟨⟨true, 1359154110561964⟩, ⟨true, 1359154110561961⟩⟩⟩, ⟨⟨⟨false, 1150131760649652765⟩, ⟨false, 1150131760649652772⟩⟩, ⟨⟨true, 80155654384738879⟩, ⟨true, 80155654384738871⟩⟩⟩,
   ⟨false, 33141578268672000⟩, ⟨false, 9223974420480000⟩, ⟨false, 4611987210240000⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩
]

def n4NodeChunk03 : List N4NodeConst := [
  ⟨⟨⟨false, 655273745782407168⟩, ⟨false, 655273745782407168⟩⟩, ⟨false, 7739722146573274⟩, ⟨false, 415430644596736⟩,
   ⟨⟨⟨true, 7567276567310517⟩, ⟨true, 7567276567310514⟩⟩, ⟨⟨true, 1624692050817460⟩, ⟨true, 1624692050817457⟩⟩⟩, ⟨⟨⟨false, 1150013111225001131⟩, ⟨false, 1150013111225001138⟩⟩, ⟨⟨true, 81840331105812631⟩, ⟨true, 81840331105812623⟩⟩⟩,
   ⟨false, 35279106182479872⟩, ⟨false, 10025605370216448⟩, ⟨false, 5012802685108224⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 668784544664518656⟩, ⟨false, 668784544664518656⟩⟩, ⟨false, 7585932900150421⟩, ⟨false, 426095540524374⟩,
   ⟨⟨⟨true, 7349855935493646⟩, ⟨true, 7349855935493643⟩⟩, ⟨⟨true, 1877763481664621⟩, ⟨true, 1877763481664618⟩⟩⟩, ⟨⟨⟨false, 1149891994140363411⟩, ⟨false, 1149891994140363418⟩⟩, ⟨⟨true, 83524832216618686⟩, ⟨true, 83524832216618678⟩⟩⟩,
   ⟨false, 37506622251073536⟩, ⟨false, 10878385555243008⟩, ⟨false, 5439192777621504⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 682295343546630144⟩, ⟨false, 682295343546630144⟩⟩, ⟨false, 7438061127570552⟩, ⟨false, 436818150075051⟩,
   ⟨⟨⟨true, 7129942068820916⟩, ⟨true, 7129942068820913⟩⟩, ⟨⟨true, 2118650380013905⟩, ⟨true, 2118650380013902⟩⟩⟩, ⟨⟨⟨false, 1149768409655628629⟩, ⟨false, 1149768409655628636⟩⟩, ⟨⟨true, 85209154102610437⟩, ⟨true, 85209154102610429⟩⟩⟩,
   ⟨false, 39825981900324864⟩, ⟨false, 11784445816209408⟩, ⟨false, 5892222908104704⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 695806142428741632⟩, ⟨false, 695806142428741632⟩⟩, ⟨false, 7295756358423112⟩, ⟨false, 447596862636032⟩,
   ⟨⟨⟨true, 6907733239002818⟩, ⟨true, 6907733239002815⟩⟩, ⟨⟨true, 2347612050626420⟩, ⟨true, 2347612050626417⟩⟩⟩, ⟨⟨⟨false, 1149642358035980271⟩, ⟨false, 1149642358035980278⟩⟩, ⟨⟨true, 86893293149625854⟩, ⟨true, 86893293149625846⟩⟩⟩,
   ⟨false, 42239040556105728⟩, ⟨false, 12745960480309248⟩, ⟨false, 6372980240154624⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 709316941310853120⟩, ⟨false, 709316941310853120⟩⟩, ⟨false, 7158694954640681⟩, ⟨false, 458430067594582⟩,
   ⟨⟨⟨true, 6683431914401972⟩, ⟨true, 6683431914401968⟩⟩, ⟨⟨true, 2564888165037742⟩, ⟨true, 2564888165037738⟩⟩⟩, ⟨⟨⟨false, 1149513839551895721⟩, ⟨false, 1149513839551895728⟩⟩, ⟨⟨true, 88577245743895236⟩, ⟨true, 88577245743895228⟩⟩⟩,
   ⟨false, 44747653644288000⟩, ⟨false, 13765147361280000⟩, ⟨false, 6882573680640000⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 722827740192964608⟩, ⟨false, 722827740192964608⟩⟩, ⟨false, 7026577599685990⟩, ⟨false, 469316154337963⟩,
   ⟨⟨⟨true, 6457244468225303⟩, ⟨true, 6457244468225300⟩⟩, ⟨⟨true, 2770701471104726⟩, ⟨true, 2770701471104723⟩⟩⟩, ⟨⟨⟨false, 1149382854479145680⟩, ⟨false, 1149382854479145687⟩⟩, ⟨⟨true, 90261008272048966⟩, ⟨true, 90261008272048958⟩⟩⟩,
   ⟨false, 47353676590743552⟩, ⟨false, 14844267759403008⟩, ⟨false, 7422133879701504⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 736338539075076096⟩, ⟨false, 736338539075076096⟩⟩, ⟨false, 6899127064210798⟩, ⟨false, 480253512253440⟩,
   ⟨⟨⟨true, 6229380877314999⟩, ⟨true, 6229380877314996⟩⟩, ⟨⟨true, 2965260213449604⟩, ⟨true, 2965260213449601⟩⟩⟩, ⟨⟨⟨false, 1149249403098793571⟩, ⟨false, 1149249403098793578⟩⟩, ⟨⟨true, 91944577121125263⟩, ⟨true, 91944577121125255⟩⟩⟩,
   ⟨false, 50058964821344256⟩, ⟨false, 15985626461503488⟩, ⟨false, 7992813230751744⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 749849337957187584⟩, ⟨false, 749849337957187584⟩⟩, ⟨false, 6776086213316612⟩, ⟨false, 491240530728278⟩,
   ⟨⟨⟨true, 6000054412111604⟩, ⟨true, 6000054412111600⟩⟩, ⟨⟨true, 3148760299228754⟩, ⟨true, 3148760299228750⟩⟩⟩, ⟨⟨⟨false, 1149113485697194940⟩, ⟨false, 1149113485697194947⟩⟩, ⟨⟨true, 93627948678577939⟩, ⟨true, 93627948678577931⟩⟩⟩,
   ⟨false, 52865373761961984⟩, ⟨false, 17191571740950528⟩, ⟨false, 8595785870475264⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 763360136839299072⟩, ⟨false, 763360136839299072⟩⟩, ⟨false, 6657216225484740⟩, ⟨false, 502275599149739⟩,
   ⟨⟨⟨true, 5769481318383085⟩, ⟨true, 5769481318383082⟩⟩, ⟨⟨true, 3321387238743109⟩, ⟨true, 3321387238743106⟩⟩⟩, ⟨⟨⟨false, 1148975102565996840⟩, ⟨false, 1148975102565996847⟩⟩, ⟨⟨true, 95311119332284146⟩, ⟨true, 95311119332284138⟩⟩⟩,
   ⟨false, 55774758838468608⟩, ⟨false, 18464495357657088⟩, ⟨false, 9232247678828544⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 776870935721410560⟩, ⟨false, 776870935721410560⟩⟩, ⟨false, 6542294997407036⟩, ⟨false, 513357106905088⟩,
   ⟨⟨⟨true, 5537880491332888⟩, ⟨true, 5537880491332884⟩⟩, ⟨⟨true, 3483317886270349⟩, ⟨true, 3483317886270345⟩⟩⟩, ⟨⟨⟨false, 1148834254002137200⟩, ⟨false, 1148834254002137207⟩⟩, ⟨⟨true, 96994085470552130⟩, ⟨true, 96994085470552122⟩⟩⟩,
   ⟨false, 58788975476736000⟩, ⟨false, 19806832558080000⟩, ⟨false, 9903416279040000⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 790381734603522048⟩, ⟨false, 790381734603522048⟩⟩, ⟨false, 6431115712473404⟩, ⟨false, 524483443381590⟩,
   ⟨⟨⟨true, 5305473142717919⟩, ⟨true, 5305473142717916⟩⟩, ⟨⟨true, 3634722003003867⟩, ⟨true, 3634722003003863⟩⟩⟩, ⟨⟨⟨false, 1148690940307844199⟩, ⟨false, 1148690940307844206⟩⟩, ⟨⟨true, 98676843482128977⟩, ⟨true, 98676843482128969⟩⟩⟩,
   ⟨false, 61909879102636032⟩, ⟨false, 21221062075219968⟩, ⟨false, 10610531037609984⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 803892533485633536⟩, ⟨false, 803892533485633536⟩⟩, ⟨false, 6323485553662551⟩, ⟨false, 535652997966507⟩,
   ⟨⟨⟨true, 5072482461624005⟩, ⟨true, 5072482461624003⟩⟩, ⟨⟨true, 3775763661022101⟩, ⟨true, 3775763661022098⟩⟩⟩, ⟨⟨⟨false, 1148545161790635607⟩, ⟨false, 1148545161790635614⟩⟩, ⟨⟨true, 100359389756208368⟩, ⟨true, 100359389756208360⟩⟩⟩,
   ⟨false, 65139325142040576⟩, ⟨false, 22709706128621568⟩, ⟨false, 11354853064310784⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 817403332367745024⟩, ⟨false, 817403332367745024⟩⟩, ⟨false, 6219224544127256⟩, ⟨false, 546864160047104⟩,
   ⟨⟨⟨true, 4839133269561496⟩, ⟨true, 4839133269561493⟩⟩, ⟨⟨true, 3906602504696093⟩, ⟨true, 3906602504696090⟩⟩⟩, ⟨⟨⟨false, 1148396918763318132⟩, ⟨false, 1148396918763318139⟩⟩, ⟨⟨true, 102041720682438319⟩, ⟨true, 102041720682438311⟩⟩⟩,
   ⟨false, 68479169020821504⟩, ⟨false, 24275330424373248⟩, ⟨false, 12137665212186624⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 830914131249856512⟩, ⟨false, 830914131249856512⟩⟩, ⟨false, 6118164500940887⟩, ⟨false, 558115319010646⟩,
   ⟨⟨⟨true, 4605651670557548⟩, ⟨true, 4605651670557546⟩⟩, ⟨⟨true, 4027394883800630⟩, ⟨true, 4027394883800627⟩⟩⟩, ⟨⟨⟨false, 1148246211543986742⟩, ⟨false, 1148246211543986749⟩⟩, ⟨⟨true, 103723832650928934⟩, ⟨true, 103723832650928926⟩⟩⟩,
   ⟨false, 71931266164850688⟩, ⟨false, 25920544155107328⟩, ⟨false, 12960272077553664⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 844424930131968000⟩, ⟨false, 844424930131968000⟩⟩, ⟨false, 6020148089329610⟩, ⟨false, 569404864244395⟩,
   ⟨⟨⟨true, 4372264696933930⟩, ⟨true, 4372264696933927⟩⟩, ⟨⟨true, 4138294870765450⟩, ⟨true, 4138294870765447⟩⟩⟩, ⟨⟨⟨false, 1148093040456023992⟩, ⟨false, 1148093040456023999⟩⟩, ⟨⟨true, 105405722052260151⟩, ⟨true, 105405722052260143⟩⟩⟩,
   ⟨false, 75497472000000000⟩, ⟨false, 27648000000000000⟩, ⟨false, 13824000000000000⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 857935729014079488⟩, ⟨false, 857935729014079488⟩⟩, ⟨false, 5925027966314048⟩, ⟨false, 580731185135616⟩,
   ⟨⟨⟨true, 4139199951470050⟩, ⟨true, 4139199951470047⟩⟩, ⟨⟨true, 4239455172938266⟩, ⟨true, 4239455172938263⟩⟩⟩, ⟨⟨⟨false, 1147937405828099320⟩, ⟨false, 1147937405828099327⟩⟩, ⟨⟨true, 107087385277489484⟩, ⟨true, 107087385277489476⟩⟩⟩,
   ⟨false, 79179641952141312⟩, ⟨false, 29460394124771328⟩, ⟨false, 14730197062385664⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩
]

def n4NodeChunk04 : List N4NodeConst := [
  ⟨⟨⟨false, 871446527896190976⟩, ⟨false, 871446527896190976⟩⟩, ⟨false, 5832666004056003⟩, ⟨false, 592092671071574⟩,
   ⟨⟨⟨true, 3906685246660337⟩, ⟨true, 3906685246660335⟩⟩, ⟨⟨true, 4331027949389961⟩, ⟨true, 4331027949389957⟩⟩⟩, ⟨⟨⟨false, 1147779307994168347⟩, ⟨false, 1147779307994168354⟩⟩, ⟨⟨true, 108768818718159767⟩, ⟨true, 108768818718159759⟩⟩⟩,
   ⟨false, 82979631447146496⟩, ⟨false, 31360466181685248⟩, ⟨false, 15680233090842624⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 884957326778302464⟩, ⟨false, 884957326778302464⟩⟩, ⟨false, 5742932584392484⟩, ⟨false, 603487711439531⟩,
   ⟨⟨⟨true, 3674948241782921⟩, ⟨true, 3674948241782919⟩⟩, ⟨⟨true, 4413165540640087⟩, ⟨true, 4413165540640084⟩⟩⟩, ⟨⟨⟨false, 1147618747293472162⟩, ⟨false, 1147618747293472169⟩⟩, ⟨⟨true, 110450018766306900⟩, ⟨true, 110450018766306892⟩⟩⟩,
   ⟨false, 86899295910887424⟩, ⟨false, 33350999309549568⟩, ⟨false, 16675499654774784⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 898468125660413952⟩, ⟨false, 898468125660413952⟩⟩, ⟨false, 5655705957061826⟩, ⟨false, 614914695626752⟩,
   ⟨⟨⟨true, 3444216078502914⟩, ⟨true, 3444216078502912⟩⟩, ⟨⟨true, 4486021118689300⟩, ⟨true, 4486021118689297⟩⟩⟩, ⟨⟨⟨false, 1147455724070536591⟩, ⟨false, 1147455724070536598⟩⟩, ⟨⟨true, 112130981814467588⟩, ⟨true, 112130981814467580⟩⟩⟩,
   ⟨false, 90940490769235968⟩, ⟨false, 35434820133715968⟩, ⟨false, 17717410066857984⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 911978924542525440⟩, ⟨false, 911978924542525440⟩⟩, ⟨false, 5570871655018520⟩, ⟨false, 626372013020502⟩,
   ⟨⟨⟨true, 3214715015738361⟩, ⟨true, 3214715015738359⟩⟩, ⟨⟨true, 4549749263890763⟩, ⟨true, 4549749263890760⟩⟩⟩, ⟨⟨⟨false, 1147290238675171456⟩, ⟨false, 1147290238675171463⟩⟩, ⟨⟨true, 113811704255687083⟩, ⟨true, 113811704255687075⟩⟩⟩,
   ⟨false, 95105071448064000⟩, ⟨false, 37614798766080000⟩, ⟨false, 18807399383040000⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 925489723424636928⟩, ⟨false, 925489723424636928⟩⟩, ⟨false, 5488321961000329⟩, ⟨false, 637858053008043⟩,
   ⟨⟨⟨true, 2986670064520172⟩, ⟨true, 2986670064520170⟩⟩, ⟨⟨true, 4604506474454868⟩, ⟨true, 4604506474454865⟩⟩⟩, ⟨⟨⟨false, 1147122291462469830⟩, ⟨false, 1147122291462469837⟩⟩, ⟨⟨true, 115492182483526922⟩, ⟨true, 115492182483526914⟩⟩⟩,
   ⟨false, 99394893373243392⟩, ⟨false, 39893848805081088⟩, ⟨false, 19946924402540544⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 939000522306748416⟩, ⟨false, 939000522306748416⟩⟩, ⟨false, 5407955420186494⟩, ⟨false, 649371204976640⟩,
   ⟨⟨⟨true, 2760304623578939⟩, ⟨true, 2760304623578937⟩⟩, ⟨⟨true, 4650451613743892⟩, ⟨true, 4650451613743889⟩⟩⟩, ⟨⟨⟨false, 1146951882792807271⟩, ⟨false, 1146951882792807278⟩⟩, ⟨⟨true, 117172412892072669⟩, ⟨true, 117172412892072661⟩⟩⟩,
   ⟨false, 103811811970646016⟩, ⟨false, 42274927335702528⟩, ⟨false, 21137463667851264⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 952511321188859904⟩, ⟨false, 952511321188859904⟩⟩, ⟨false, 5329676394369859⟩, ⟨false, 660909858313558⟩,
   ⟨⟨⟨true, 2535840116391699⟩, ⟨true, 2535840116391697⟩⟩, ⟨⟨true, 4687746299961351⟩, ⟨true, 4687746299961348⟩⟩⟩, ⟨⟨⟨false, 1146779013031841050⟩, ⟨false, 1146779013031841057⟩⟩, ⟨⟨true, 118852391875941650⟩, ⟨true, 118852391875941642⟩⟩⟩,
   ⟨false, 108357682666143744⟩, ⟨false, 44761034929471488⟩, ⟨false, 22380517464735744⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 966022120070971392⟩, ⟨false, 966022120070971392⟩⟩, ⟨false, 5253394653577034⟩, ⟨false, 672472402406059⟩,
   ⟨⟨⟨true, 2313495630420112⟩, ⟨true, 2313495630420110⟩⟩, ⟨⟨true, 4716555242362555⟩, ⟨true, 4716555242362552⟩⟩⟩, ⟨⟨⟨false, 1146603682550509365⟩, ⟨false, 1146603682550509372⟩⟩, ⟨⟨true, 120532115830290689⟩, ⟨true, 120532115830290681⟩⟩⟩,
   ⟨false, 113034360885608448⟩, ⟨false, 47355215644459008⟩, ⟨false, 23677607822229504⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 979532918953082880⟩, ⟨false, 979532918953082880⟩⟩, ⟨false, 5179025001522080⟩, ⟨false, 684057226641408⟩,
   ⟨⟨⟨true, 2093487559268523⟩, ⟨true, 2093487559268521⟩⟩, ⟨⟨true, 4737046527698206⟩, ⟨true, 4737046527698203⟩⟩⟩, ⟨⟨⟨false, 1146425891725030548⟩, ⟨false, 1146425891725030555⟩⟩, ⟨⟨true, 122211581150823845⟩, ⟨true, 122211581150823837⟩⟩⟩,
   ⟨false, 117843702054912000⟩, ⟨false, 50060557025280000⟩, ⟨false, 25030278512640000⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 993043717835194368⟩, ⟨false, 993043717835194368⟩⟩, ⟨false, 5106486931669903⟩, ⟨false, 695662720406870⟩,
   ⟨⟨⟨true, 1876029248485688⟩, ⟨true, 1876029248485685⟩⟩, ⟨⟨true, 4749391860242857⟩, ⟨true, 4749391860242854⟩⟩⟩, ⟨⟨⟨false, 1146245640936902252⟩, ⟨false, 1146245640936902259⟩⟩, ⟨⟨true, 123890784233800141⟩, ⟨true, 123890784233800133⟩⟩⟩,
   ⟨false, 122787561599926272⟩, ⟨false, 52880190103093248⟩, ⟨false, 26440095051546624⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1006554516717305856⟩, ⟨false, 1006554516717305856⟩⟩, ⟨false, 5035704311032778⟩, ⟨false, 707287273089707⟩,
   ⟨⟨⟨true, 1661330645727754⟩, ⟨true, 1661330645727751⟩⟩, ⟨⟨true, 4753766758447434⟩, ⟨true, 4753766758447431⟩⟩⟩, ⟨⟨⟨false, 1146062930572900642⟩, ⟨false, 1146062930572900649⟩⟩, ⟨⟨true, 125569721476041308⟩, ⟨true, 125569721476041300⟩⟩⟩,
   ⟨false, 127867794946523136⟩, ⟨false, 55817289395601408⟩, ⟨false, 27908644697800704⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1020065315599417344⟩, ⟨false, 1020065315599417344⟩⟩, ⟨false, 4966605089128459⟩, ⟨false, 718929274077184⟩,
   ⟨⟨⟨true, 1449597955992354⟩, ⟨true, 1449597955992352⟩⟩, ⟨⟨true, 4750350710983233⟩, ⟨true, 4750350710983230⟩⟩⟩, ⟨⟨⟨false, 1145877761025079554⟩, ⟨false, 1145877761025079561⟩⟩, ⟨⟨true, 127248389274939501⟩, ⟨true, 127248389274939493⟩⟩⟩,
   ⟨false, 133086257520574464⟩, ⟨false, 58875072907051008⟩, ⟨false, 29437536453525504⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1033576114481528832⟩, ⟨false, 1033576114481528832⟩⟩, ⟨false, 4899121029796434⟩, ⟨false, 730587112756566⟩,
   ⟨⟨⟨true, 1241033302624362⟩, ⟨true, 1241033302624358⟩⟩, ⟨⟨true, 4739327294708614⟩, ⟨true, 4739327294708610⟩⟩⟩, ⟨⟨⟨false, 1145690132690769662⟩, ⟨false, 1145690132690769669⟩⟩, ⟨⟨true, 128926784028465043⟩, ⟨true, 128926784028465035⟩⟩⟩,
   ⟨false, 138444804747952128⟩, ⟨false, 62056802128232448⟩, ⟨false, 31028401064116224⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1047086913363640320⟩, ⟨false, 1047086913363640320⟩⟩, ⟨false, 4833187463808151⟩, ⟨false, 742259178515115⟩,
   ⟨⟨⟨true, 1035834394783084⟩, ⟨true, 1035834394783081⟩⟩, ⟨⟨true, 4720884256884087⟩, ⟨true, 4720884256884084⟩⟩⟩, ⟨⟨⟨false, 1145500045972577624⟩, ⟨false, 1145500045972577631⟩⟩, ⟨⟨true, 130604902135174149⟩, ⟨true, 130604902135174141⟩⟩⟩,
   ⟨false, 143945292054528000⟩, ⟨false, 65365782036480000⟩, ⟨false, 32682891018240000⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1060597712245751808⟩, ⟨false, 1060597712245751808⟩⟩, ⟨false, 4768743060415470⟩, ⟨false, 753943860740096⟩,
   ⟨⟨⟨true, 834194202048395⟩, ⟨true, 834194202048392⟩⟩, ⟨⟨true, 4695213563782748⟩, ⟨true, 4695213563782744⟩⟩⟩, ⟨⟨⟨false, 1145307501278385210⟩, ⟨false, 1145307501278385217⟩⟩, ⟨⟨true, 132282739994216650⟩, ⟨true, 132282739994216642⟩⟩⟩,
   ⟨false, 149589574866173952⟩, ⟨false, 68805361095671808⟩, ⟨false, 34402680547835904⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1074108511127863296⟩, ⟨false, 1074108511127863296⟩⟩, ⟨false, 4705729616169687⟩, ⟨false, 765639548818774⟩,
   ⟨⟨⟨true, 636300636829542⟩, ⟨true, 636300636829539⟩⟩, ⟨⟨true, 4662511417687486⟩, ⟨true, 4662511417687483⟩⟩⟩, ⟨⟨⟨false, 1145112499021348442⟩, ⟨false, 1145112499021348449⟩⟩, ⟨⟨true, 133960294005343725⟩, ⟨true, 133960294005343717⟩⟩⟩,
   ⟨false, 155379508608761856⟩, ⟨false, 72378931256229888⟩, ⟨false, 36189465628114944⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩
]

def n4NodeChunk05 : List N4NodeConst := [
  ⟨⟨⟨false, 1087619310009974784⟩, ⟨false, 1087619310009974784⟩⟩, ⟨false, 4644091859508213⟩, ⟨false, 777344632138411⟩,
   ⟨⟨⟨true, 442336245225213⟩, ⟨true, 442336245225210⟩⟩, ⟨⟨true, 4622978244131115⟩, ⟨true, 4622978244131112⟩⟩⟩, ⟨⟨⟨false, 1144915039619896691⟩, ⟨false, 1144915039619896698⟩⟩, ⟨⟨true, 135637560568915626⟩, ⟨true, 135637560568915618⟩⟩⟩,
   ⟨false, 161316948708163584⟩, ⟨false, 76089927955120128⟩, ⟨false, 38044963977560064⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1101130108892086272⟩, ⟨false, 1101130108892086272⟩⟩, ⟨false, 4583777269755451⟩, ⟨false, 789057500086272⟩,
   ⟨⟨⟨true, 252477906966833⟩, ⟨true, 252477906966830⟩⟩, ⟨⟨true, 4576818651117744⟩, ⟨true, 4576818651117741⟩⟩⟩, ⟨⟨⟨false, 1144715123497731794⟩, ⟨false, 1144715123497731801⟩⟩, ⟨⟨true, 137314536085909395⟩, ⟨true, 137314536085909387⟩⟩⟩,
   ⟨false, 167403750590251008⟩, ⟨false, 79941830115852288⟩, ⟨false, 39970915057926144⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1114640907774197760⟩, ⟨false, 1114640907774197760⟩⟩, ⟨false, 4524735909312649⟩, ⟨false, 800776542049622⟩,
   ⟨⟨⟨true, 66896545059145⟩, ⟨true, 66896545059143⟩⟩, ⟨⟨true, 4524241361961356⟩, ⟨true, 4524241361961353⟩⟩⟩, ⟨⟨⟨false, 1144512751083827131⟩, ⟨false, 1144512751083827138⟩⟩, ⟨⟨true, 138991216957926600⟩, ⟨true, 138991216957926592⟩⟩⟩,
   ⟨false, 173641769680896000⟩, ⟨false, 83938160148480000⟩, ⟨false, 41969080074240000⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1128151706656309248⟩, ⟨false, 1128151706656309248⟩⟩, ⟨false, 4466920267931924⟩, ⟨false, 812500147415723⟩,
   ⟨⟨⟨false, 114243154287170⟩, ⟨false, 114243154287173⟩⟩, ⟨⟨true, 4465459123288345⟩, ⟨true, 4465459123288342⟩⟩⟩, ⟨⟨⟨false, 1144307922812426718⟩, ⟨false, 1144307922812426725⟩⟩, ⟨⟨true, 140667599587201041⟩, ⟨true, 140667599587201033⟩⟩⟩,
   ⟨false, 180032861405970432⟩, ⟨false, 88082483949600768⟩, ⟨false, 44041241974800384⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1141662505538420736⟩, ⟨false, 1141662505538420736⟩⟩, ⟨false, 4410285118071594⟩, ⟨false, 824226705571840⟩,
   ⟨⟨⟨false, 290783010856633⟩, ⟨false, 290783010856635⟩⟩, ⟨⟨true, 4400688589673228⟩, ⟨true, 4400688589673225⟩⟩⟩, ⟨⟨⟨false, 1144100639123044262⟩, ⟨false, 1144100639123044269⟩⟩, ⟨⟨true, 142343680376606483⟩, ⟨true, 142343680376606475⟩⟩⟩,
   ⟨false, 186578881191346176⟩, ⟨false, 92378410902355968⟩, ⟨false, 46189205451177984⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1155173304420532224⟩, ⟨false, 1155173304420532224⟩⟩, ⟨false, 4354787380425944⟩, ⟨false, 835462116321963⟩,
   ⟨⟨⟨false, 462571608211500⟩, ⟨false, 462571608211503⟩⟩, ⟨⟨true, 4330150186309186⟩, ⟨true, 4330150186309184⟩⟩⟩, ⟨⟨⟨false, 1143890900460462231⟩, ⟨false, 1143890900460462238⟩⟩, ⟨⟨true, 144019455729664366⟩, ⟨true, 144019455729664358⟩⟩⟩,
   ⟨false, 193281684462895104⟩, ⟨false, 96829593876430848⟩, ⟨false, 48414796938215424⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1168684103302643712⟩, ⟨false, 1168684103302643712⟩⟩, ⟨false, 4300385998805971⟩, ⟨false, 844211904228011⟩,
   ⟨⟨⟨false, 629464539526286⟩, ⟨false, 629464539526289⟩⟩, ⟨⟨true, 4254067951056306⟩, ⟨true, 4254067951056302⟩⟩⟩, ⟨⟨⟨false, 1143678707274730887⟩, ⟨false, 1143678707274730894⟩⟩, ⟨⟨true, 145694922050551527⟩, ⟨true, 145694922050551519⟩⟩⟩,
   ⟨false, 200143126646489088⟩, ⟨false, 101439729228054528⟩, ⟨false, 50719864614027264⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1182194902184755200⟩, ⟨false, 1182194902184755200⟩⟩, ⟨false, 4247041823620251⟩, ⟨false, 852891093609131⟩,
   ⟨⟨⟨false, 791324640969090⟩, ⟨false, 791324640969093⟩⟩, ⟨⟨true, 4172669357159111⟩, ⟨true, 4172669357159107⟩⟩⟩, ⟨⟨⟨false, 1143464060021167331⟩, ⟨false, 1143464060021167338⟩⟩, ⟨⟨true, 147370075744107911⟩, ⟨true, 147370075744107903⟩⟩⟩,
   ⟨false, 207165063168000000⟩, ⟨false, 106212556800000000⟩, ⟨false, 53106278400000000⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1195705701066866688⟩, ⟨false, 1195705701066866688⟩⟩, ⟨false, 4194717503279118⟩, ⟨false, 861498073852587⟩,
   ⟨⟨⟨false, 948022212149745⟩, ⟨false, 948022212149748⟩⟩, ⟨⟨true, 4086185117880231⟩, ⟨true, 4086185117880227⟩⟩⟩, ⟨⟨⟨false, 1143246959160354518⟩, ⟨false, 1143246959160354525⟩⟩, ⟨⟨true, 149044913215844289⟩, ⟨true, 149044913215844281⟩⟩⟩,
   ⟨false, 214349349453299712⟩, ⟨false, 111151859921584128⟩, ⟨false, 55575929960792064⟩,
   ⟨false, 1⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1209216499948978176⟩, ⟨false, 1209216499948978176⟩⟩, ⟨false, 4143377382896948⟩, ⟨false, 870031234345643⟩,
   ⟨⟨⟨false, 1099435223181123⟩, ⟨false, 1099435223181126⟩⟩, ⟨⟨true, 3994848974257922⟩, ⟨true, 3994848974257919⟩⟩⟩, ⟨⟨⟨false, 1143027405158140274⟩, ⟨false, 1143027405158140281⟩⟩, ⟨⟨true, 150719430871949976⟩, ⟨true, 150719430871949968⟩⟩⟩,
   ⟨false, 221697840928260096⟩, ⟨false, 116261465408667648⟩, ⟨false, 58130732704333824⟩,
   ⟨false, 2⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1222727298831089664⟩, ⟨false, 1222727298831089664⟩⟩, ⟨false, 4092987409732649⟩, ⟨false, 878488964475563⟩,
   ⟨⟨⟨false, 1245449507927238⟩, ⟨false, 1245449507927241⟩⟩, ⟨⟨true, 3898897467160844⟩, ⟨true, 3898897467160841⟩⟩⟩, ⟨⟨⟨false, 1142805398485636294⟩, ⟨false, 1142805398485636301⟩⟩, ⟨⟨true, 152393625119300528⟩, ⟨true, 152393625119300520⟩⟩⟩,
   ⟨false, 229212393018753024⟩, ⟨false, 121545243563655168⟩, ⟨false, 60772621781827584⟩,
   ⟨false, 2⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1236238097713201152⟩, ⟨false, 1236238097713201152⟩⟩, ⟨false, 4043515044848878⟩, ⟨false, 886869653629611⟩,
   ⟨⟨⟨false, 1385958943039951⟩, ⟨false, 1385958943039954⟩⟩, ⟨⟨true, 3798569694783278⟩, ⟨true, 3798569694783275⟩⟩⟩, ⟨⟨⟨false, 1142580939619217132⟩, ⟨false, 1142580939619217139⟩⟩, ⟨⟨true, 154067492365465467⟩, ⟨true, 154067492365465459⟩⟩⟩,
   ⟨false, 236894861150650368⟩, ⟨false, 127007108175495168⟩, ⟨false, 63503554087747584⟩,
   ⟨false, 3⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1249748896595312640⟩, ⟨false, 1249748896595312640⟩⟩, ⟨false, 3994929180519776⟩, ⟨false, 895171691195051⟩,
   ⟨⟨⟨false, 1520865612415215⟩, ⟨false, 1520865612415218⟩⟩, ⟨⟨true, 3694107056697248⟩, ⟨true, 3694107056697246⟩⟩⟩, ⟨⟨⟨false, 1142354029040519178⟩, ⟨false, 1142354029040519185⟩⟩, ⟨⟨true, 155741029018715982⟩, ⟨true, 155741029018715974⟩⟩⟩,
   ⟨false, 244747100749824000⟩, ⟨false, 132651016519680000⟩, ⟨false, 66325508259840000⟩,
   ⟨false, 4⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1263259695477424128⟩, ⟨false, 1263259695477424128⟩⟩, ⟨false, 3947200062957542⟩, ⟨false, 903393466559147⟩,
   ⟨⟨⟨false, 1650079956729633⟩, ⟨false, 1650079956729636⟩⟩, ⟨⟨true, 3585752985554224⟩, ⟨true, 3585752985554221⟩⟩⟩, ⟨⟨⟨false, 1142124667236439623⟩, ⟨false, 1142124667236439630⟩⟩, ⟨⟨true, 157414231488032634⟩, ⟨true, 157414231488032626⟩⟩⟩,
   ⟨false, 252770967242145792⟩, ⟨false, 138480969358245888⟩, ⟨false, 69240484679122944⟩,
   ⟨false, 6⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1276770494359535616⟩, ⟨false, 1276770494359535616⟩⟩, ⟨false, 3900299219962481⟩, ⟨false, 911533369109163⟩,
   ⟨⟨⟨false, 1773520907748773⟩, ⟨false, 1773520907748776⟩⟩, ⟨⟨true, 3473752667507701⟩, ⟨true, 3473752667507698⟩⟩⟩, ⟨⟨⟨false, 1141892854699135420⟩, ⟨false, 1141892854699135427⟩⟩, ⟨⟨true, 159087096183113070⟩, ⟨true, 159087096183113062⟩⟩⟩,
   ⟨false, 260968316053487616⟩, ⟨false, 144501010939772928⟩, ⟨false, 72250505469886464⟩,
   ⟨false, 9⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1290281293241647104⟩, ⟨false, 1290281293241647104⟩⟩, ⟨false, 3854199393133937⟩, ⟨false, 919589788232363⟩,
   ⟨⟨⟨false, 1891116007129938⟩, ⟨false, 1891116007129941⟩⟩, ⟨⟨true, 3358352752408631⟩, ⟨true, 3358352752408627⟩⟩⟩, ⟨⟨⟨false, 1141658591926022222⟩, ⟨false, 1141658591926022229⟩⟩, ⟨⟨true, 160759619514379719⟩, ⟨true, 160759619514379711⟩⟩⟩,
   ⟨false, 269341002609721344⟩, ⟨false, 150715228999385088⟩, ⟨false, 75357614499692544⟩,
   ⟨false, 14⟩, ⟨false, 1⟩⟩
]

def n4NodeChunk06 : List N4NodeConst := [
  ⟨⟨⟨false, 1303792092123758592⟩, ⟨false, 1303792092123758592⟩⟩, ⟨false, 3808874474314788⟩, ⟨false, 927561113316011⟩,
   ⟨⟨⟨false, 2002801509474047⟩, ⟨false, 2002801509474050⟩⟩, ⟨⟨true, 3239801054807922⟩, ⟨true, 3239801054807920⟩⟩⟩, ⟨⟨⟨false, 1141421879419773312⟩, ⟨false, 1141421879419773319⟩⟩, ⟨⟨true, 162431797892987495⟩, ⟨true, 162431797892987487⟩⟩⟩,
   ⟨false, 277890882336718848⟩, ⟨false, 157127754758750208⟩, ⟨false, 78563877379375104⟩,
   ⟨false, 20⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1317302891005870080⟩, ⟨false, 1317302891005870080⟩⟩, ⟨false, 3764299445959817⟩, ⟨false, 935445733747371⟩,
   ⟨⟨⟨false, 2108522469413674⟩, ⟨false, 2108522469413677⟩⟩, ⟨⟨true, 3118346246783784⟩, ⟨true, 3118346246783782⟩⟩⟩, ⟨⟨⟨false, 1141182717688318540⟩, ⟨false, 1141182717688318547⟩⟩, ⟨⟨true, 164103627730831505⟩, ⟨true, 164103627730831497⟩⟩⟩,
   ⟨false, 286619810660352000⟩, ⟨false, 163742762926080000⟩, ⟨false, 81871381463040000⟩,
   ⟨false, 30⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1330813689887981568⟩, ⟨false, 1330813689887981568⟩⟩, ⟨false, 3720450325153590⟩, ⟨false, 943242038913707⟩,
   ⟨⟨⟨false, 2208232812557241⟩, ⟨false, 2208232812557244⟩⟩, ⟨⟨true, 2994237543596171⟩, ⟨true, 2994237543596169⟩⟩⟩, ⟨⟨⟨false, 1140941107244843214⟩, ⟨false, 1140941107244843221⟩⟩, ⟨⟨true, 165775105440554739⟩, ⟨true, 165775105440554731⟩⟩⟩,
   ⟨false, 295529643006492672⟩, ⟨false, 170564471696130048⟩, ⟨false, 85282235848065024⟩,
   ⟨false, 43⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1344324488770093056⟩, ⟨false, 1344324488770093056⟩⟩, ⟨false, 3677304111017702⟩, ⟨false, 950948418202283⟩,
   ⟨⟨⟨false, 2301895390142685⟩, ⟨false, 2301895390142690⟩⟩, ⟨⟨true, 2867724383155859⟩, ⟨true, 2867724383155856⟩⟩⟩, ⟨⟨⟨false, 1140697048607787007⟩, ⟨false, 1140697048607787014⟩⟩, ⟨⟨true, 167446227435555773⟩, ⟨true, 167446227435555765⟩⟩⟩,
   ⟨false, 304622234801012736⟩, ⟨false, 177597142750199808⟩, ⟨false, 88798571375099904⟩,
   ⟨false, 63⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1357835287652204544⟩, ⟨false, 1357835287652204544⟩⟩, ⟨false, 3634838735271423⟩, ⟨false, 958563261000363⟩,
   ⟨⟨⟨false, 2389482017287493⟩, ⟨false, 2389482017287496⟩⟩, ⟨⟨true, 2739056100281285⟩, ⟨true, 2739056100281283⟩⟩⟩, ⟨⟨⟨false, 1140450542300842848⟩, ⟨false, 1140450542300842855⟩⟩, ⟨⟨true, 169116990129996468⟩, ⟨true, 169116990129996460⟩⟩⟩,
   ⟨false, 313899441469784064⟩, ⟨false, 184845081256132608⟩, ⟨false, 92422540628066304⟩,
   ⟨false, 92⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1371346086534316032⟩, ⟨false, 1371346086534316032⟩⟩, ⟨false, 3593033015729447⟩, ⟨false, 966084956695211⟩,
   ⟨⟨⟨false, 2470973494755977⟩, ⟨false, 2470973494755980⟩⟩, ⟨⟨true, 2608481596702266⟩, ⟨true, 2608481596702264⟩⟩⟩, ⟨⟨⟨false, 1140201588852955794⟩, ⟨false, 1140201588852955801⟩⟩, ⟨⟨true, 170787389938809652⟩, ⟨true, 170787389938809644⟩⟩⟩,
   ⟨false, 323363118438678528⟩, ⟨false, 192312635868315648⟩, ⟨false, 96156317934157824⟩,
   ⟨false, 134⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1384856885416427520⟩, ⟨false, 1384856885416427520⟩⟩, ⟨false, 3551866612533999⟩, ⟨false, 973511894674091⟩,
   ⟨⟨⟨false, 2546359614198654⟩, ⟨false, 2546359614198657⟩⟩, ⟨⟨true, 2476249007755659⟩, ⟨true, 2476249007755657⟩⟩⟩, ⟨⟨⟨false, 1139950188798321893⟩, ⟨false, 1139950188798321900⟩⟩, ⟨⟨true, 172457423277706825⟩, ⟨true, 172457423277706817⟩⟩⟩,
   ⟨false, 333015121133568000⟩, ⟨false, 200004198727680000⟩, ⟨false, 100002099363840000⟩,
   ⟨false, 195⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1398367684298539008⟩, ⟨false, 1398367684298539008⟩⟩, ⟨false, 3511319986936512⟩, ⟨false, 980842464324267⟩,
   ⟨⟨⟨false, 2615639146852837⟩, ⟨false, 2615639146852840⟩⟩, ⟨⟨true, 2342605366703939⟩, ⟨true, 2342605366703937⟩⟩⟩, ⟨⟨⟨false, 1139696342676387045⟩, ⟨false, 1139696342676387052⟩⟩, ⟨⟨true, 174127086563185850⟩, ⟨true, 174127086563185842⟩⟩⟩,
   ⟨false, 342857304980324352⟩, ⟨false, 207924205461700608⟩, ⟨false, 103962102730850304⟩,
   ⟨false, 281⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1411878483180650496⟩, ⟨false, 1411878483180650496⟩⟩, ⟨false, 3471374362458535⟩, ⟨false, 988075055033003⟩,
   ⟨⟨⟨false, 2678819815727691⟩, ⟨false, 2678819815727694⟩⟩, ⟨⟨true, 2207796267593288⟩, ⟨true, 2207796267593286⟩⟩⟩, ⟨⟨⟨false, 1139440051031845837⟩, ⟨false, 1139440051031845844⟩⟩, ⟨⟨true, 175796376212538632⟩, ⟨true, 175796376212538624⟩⟩⟩,
   ⟨false, 352891525404819456⟩, ⟨false, 216077135184396288⟩, ⟨false, 108038567592198144⟩,
   ⟨false, 405⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1425389282062761984⟩, ⟨false, 1425389282062761984⟩⟩, ⟨false, 3432011688272961⟩, ⟨false, 995208056187563⟩,
   ⟨⟨⟨false, 2735918251331235⟩, ⟨false, 2735918251331238⟩⟩, ⟨⟨true, 2072065527553063⟩, ⟨true, 2072065527553061⟩⟩⟩, ⟨⟨⟨false, 1139181314414640379⟩, ⟨false, 1139181314414640386⟩⟩, ⟨⟨true, 177465288643858818⟩, ⟨true, 177465288643858810⟩⟩⟩,
   ⟨false, 363119637832925184⟩, ⟨false, 224467510496329728⟩, ⟨false, 112233755248164864⟩,
   ⟨false, 581⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1438900080944873472⟩, ⟨false, 1438900080944873472⟩⟩, ⟨false, 3393214604658451⟩, ⟨false, 1002239857175211⟩,
   ⟨⟨⟨false, 2786959931030790⟩, ⟨false, 2786959931030793⟩⟩, ⟨⟨true, 1935654849423282⟩, ⟨true, 1935654849423280⟩⟩⟩, ⟨⟨⟨false, 1138920133379959121⟩, ⟨false, 1138920133379959128⟩⟩, ⟨⟨true, 179133820276049469⟩, ⟨true, 179133820276049461⟩⟩⟩,
   ⟨false, 373543497690513408⟩, ⟨false, 233099897484607488⟩, ⟨false, 116549948742303744⟩,
   ⟨false, 832⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1452410879826984960⟩, ⟨false, 1452410879826984960⟩⟩, ⟨false, 3354966410395103⟩, ⟨false, 1009168847383211⟩,
   ⟨⟨⟨false, 2831979102172257⟩, ⟨false, 2831979102172260⟩⟩, ⟨⟨true, 1798803485580967⟩, ⟨true, 1798803485580965⟩⟩⟩, ⟨⟨⟨false, 1138656508488235662⟩, ⟨false, 1138656508488235669⟩⟩, ⟨⟨true, 180801967528830760⟩, ⟨true, 180801967528830752⟩⟩⟩,
   ⟨false, 384164960403456000⟩, ⟨false, 241978905722880000⟩, ⟨false, 120989452861440000⟩,
   ⟨false, 1186⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1465921678709096448⟩, ⟨false, 1465921678709096448⟩⟩, ⟨false, 3317251031970529⟩, ⟨false, 1015993416198827⟩,
   ⟨⟨⟨false, 2871018689117196⟩, ⟨false, 2871018689117199⟩⟩, ⟨⟨true, 1661747903819731⟩, ⟨true, 1661747903819729⟩⟩⟩, ⟨⟨⟨false, 1138390440305147552⟩, ⟨false, 1138390440305147559⟩⟩, ⟨⟨true, 182469726822747649⟩, ⟨true, 182469726822747641⟩⟩⟩,
   ⟨false, 394985881397624832⟩, ⟨false, 251109188271341568⟩, ⟨false, 125554594135670784⟩,
   ⟨false, 1686⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1479432477591207936⟩, ⟨false, 1479432477591207936⟩⟩, ⟨false, 3280052994486115⟩, ⟨false, 1022711953009323⟩,
   ⟨⟨⟨false, 2904130184389972⟩, ⟨false, 2904130184389975⟩⟩, ⟨⟨true, 1524721456119796⟩, ⟨true, 1524721456119793⟩⟩⟩, ⟨⟨⟨false, 1138121929401615071⟩, ⟨false, 1138121929401615078⟩⟩, ⟨⟨true, 184137094579177569⟩, ⟨true, 184137094579177561⟩⟩⟩,
   ⟨false, 406008116098891776⟩, ⟨false, 260495441676730368⟩, ⟨false, 130247720838365184⟩,
   ⟨false, 2390⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1492943276473319424⟩, ⟨false, 1492943276473319424⟩⟩, ⟨false, 3243357394150222⟩, ⟨false, 1029322847201963⟩,
   ⟨⟨⟨false, 2931373524160094⟩, ⟨false, 2931373524160098⟩⟩, ⟨⟨true, 1387954051127647⟩, ⟨true, 1387954051127644⟩⟩⟩, ⟨⟨⟨false, 1137850976353800009⟩, ⟨false, 1137850976353800016⟩⟩, ⟨⟨true, 185804067220338095⟩, ⟨true, 185804067220338087⟩⟩⟩,
   ⟨false, 417233519933128704⟩, ⟨false, 270142405972328448⟩, ⟨false, 135071202986164224⟩,
   ⟨false, 3376⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1506454075355430912⟩, ⟨false, 1506454075355430912⟩⟩, ⟨false, 3207149872262476⟩, ⟨false, 1035824488164011⟩,
   ⟨⟨⟨false, 2952816948317220⟩, ⟨false, 2952816948317223⟩⟩, ⟨⟨true, 1251671831145741⟩, ⟨true, 1251671831145739⟩⟩⟩, ⟨⟨⟨false, 1137577581743104428⟩, ⟨false, 1137577581743104435⟩⟩, ⟨⟨true, 187470641169294632⟩, ⟨true, 187470641169294624⟩⟩⟩,
   ⟨false, 428663948326207488⟩, ⟨false, 280054864677961728⟩, ⟨false, 140027432338980864⟩,
   ⟨false, 4753⟩, ⟨false, 1⟩⟩
]

def n4NodeChunk07 : List N4NodeConst := [
  ⟨⟨⟨false, 1519964874237542400⟩, ⟨false, 1519964874237542400⟩⟩, ⟨false, 3171416590594110⟩, ⟨false, 1042215265282731⟩,
   ⟨⟨⟨false, 2968536845428227⟩, ⟨false, 2968536845428230⟩⟩, ⟨⟨true, 1116096854412978⟩, ⟨true, 1116096854412976⟩⟩⟩, ⟨⟨⟨false, 1137301746156169415⟩, ⟨false, 1137301746156169422⟩⟩, ⟨⟨true, 189136812849968082⟩, ⟨true, 189136812849968074⟩⟩⟩,
   ⟨false, 440301256704000000⟩, ⟨false, 290237644800000000⟩, ⟨false, 145118822400000000⟩,
   ⟨false, 6673⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1533475673119653888⟩, ⟨false, 1533475673119653888⟩⟩, ⟨false, 3136144208077920⟩, ⟨false, 1048493567945387⟩,
   ⟨⟨⟨false, 2978617582896893⟩, ⟨false, 2978617582896896⟩⟩, ⟨⟨true, 981446783436086⟩, ⟨true, 981446783436083⟩⟩⟩, ⟨⟨⟨false, 1137023470184873823⟩, ⟨false, 1137023470184873830⟩⟩, ⟨⟨true, 190802578687142523⟩, ⟨true, 190802578687142515⟩⟩⟩,
   ⟨false, 452147300492378112⟩, ⟨false, 300695616831356928⟩, ⟨false, 150347808415678464⟩,
   ⟨false, 9341⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1546986472001765376⟩, ⟨false, 1546986472001765376⟩⟩, ⟨false, 3101319858727717⟩, ⟨false, 1054657785539243⟩,
   ⟨⟨⟨false, 2983151322677323⟩, ⟨false, 2983151322677326⟩⟩, ⟨⟨true, 847934580110584⟩, ⟨true, 847934580110581⟩⟩⟩, ⟨⟨⟨false, 1136742754426332999⟩, ⟨false, 1136742754426333006⟩⟩, ⟨⟨true, 192467935106472878⟩, ⟨true, 192467935106472870⟩⟩⟩,
   ⟨false, 464203935117213696⟩, ⟨false, 311433694751490048⟩, ⟨false, 155716847375745024⟩,
   ⟨false, 13036⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1560497270883876864⟩, ⟨false, 1560497270883876864⟩⟩, ⟨false, 3066931130714962⟩, ⟨false, 1060706307451563⟩,
   ⟨⟨⟨false, 2982237822922027⟩, ⟨false, 2982237822922030⟩⟩, ⟨⟨true, 715768208347542⟩, ⟨true, 715768208347540⟩⟩⟩, ⟨⟨⟨false, 1136459599482897505⟩, ⟨false, 1136459599482897512⟩⟩, ⟨⟨true, 194132878534492586⟩, ⟨true, 194132878534492578⟩⟩⟩,
   ⟨false, 476473016004378624⟩, ⟨false, 322456836026400768⟩, ⟨false, 161228418013200384⟩,
   ⟨false, 18140⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1574008069765988352⟩, ⟨false, 1574008069765988352⟩⟩, ⟨false, 3032966046526894⟩, ⟨false, 1066637523069611⟩,
   ⟨⟨⟨false, 2975984225974574⟩, ⟨false, 2975984225974576⟩⟩, ⟨⟨true, 585150344899037⟩, ⟨true, 585150344899034⟩⟩⟩, ⟨⟨⟨false, 1136174005962151830⟩, ⟨false, 1136174005962151837⟩⟩, ⟨⟨true, 195797405398621267⟩, ⟨true, 195797405398621259⟩⟩⟩,
   ⟨false, 488956398579744768⟩, ⟨false, 333770041608634368⟩, ⟨false, 166885020804317184⟩,
   ⟨false, 25172⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1587518868648099840⟩, ⟨false, 1587518868648099840⟩⟩, ⟨false, 2999413044149314⟩, ⟨false, 1072449821780651⟩,
   ⟨⟨⟨false, 2964504833144802⟩, ⟨false, 2964504833144805⟩⟩, ⟨⟨true, 456278099050893⟩, ⟨true, 456278099050891⟩⟩⟩, ⟨⟨⟨false, 1135885974476913073⟩, ⟨false, 1135885974476913080⟩⟩, ⟨⟨true, 197461512127172392⟩, ⟨true, 197461512127172384⟩⟩⟩,
   ⟨false, 501655938269184000⟩, ⟨false, 345378355937280000⟩, ⟨false, 172689177968640000⟩,
   ⟨false, 34831⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1601029667530211328⟩, ⟨false, 1601029667530211328⟩⟩, ⟨false, 2966260959205440⟩, ⟨false, 1078141592971947⟩,
   ⟨⟨⟨false, 2947920866731783⟩, ⟨false, 2947920866731786⟩⟩, ⟨⟨true, 329342741826131⟩, ⟨true, 329342741826128⟩⟩⟩, ⟨⟨⟨false, 1135595505645229641⟩, ⟨false, 1135595505645229648⟩⟩, ⟨⟨true, 199125195149360944⟩, ⟨true, 199125195149360936⟩⟩⟩,
   ⟨false, 514573490498568192⟩, ⟨false, 357286866937970688⟩, ⟨false, 178643433468985344⟩,
   ⟨false, 48064⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1614540466412322816⟩, ⟨false, 1614540466412322816⟩⟩, ⟨false, 2933499008001748⟩, ⟨false, 1083711226030763⟩,
   ⟨⟨⟨false, 2926360219785883⟩, ⟨false, 2926360219785885⟩⟩, ⟨⟨true, 204529445316405⟩, ⟨true, 204529445316402⟩⟩⟩, ⟨⟨⟨false, 1135302600090379919⟩, ⟨false, 1135302600090379926⟩⟩, ⟨⟨true, 200788450895311082⟩, ⟨true, 200788450895311074⟩⟩⟩,
   ⟨false, 527710910693769216⟩, ⟨false, 369500706022883328⟩, ⟨false, 184750353011441664⟩,
   ⟨false, 66146⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1628051265294434304⟩, ⟨false, 1628051265294434304⟩⟩, ⟨false, 2901116771421776⟩, ⟨false, 1089157110344363⟩,
   ⟨⟨⟨false, 2899957194126416⟩, ⟨false, 2899957194126418⟩⟩, ⟨⟨true, 82017032731751⟩, ⟨true, 82017032731748⟩⟩⟩, ⟨⟨⟨false, 1135007258440870932⟩, ⟨false, 1135007258440870939⟩⟩, ⟨⟨true, 202451275796063800⟩, ⟨true, 202451275796063792⟩⟩⟩,
   ⟨false, 541070054280658944⟩, ⟨false, 382025048090738688⟩, ⟨false, 191012524045369344⟩,
   ⟨false, 90788⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1641562064176545792⟩, ⟨false, 1641562064176545792⟩⟩, ⟨false, 2869104179623071⟩, ⟨false, 1094477635300011⟩,
   ⟨⟨⟨false, 2868852227155371⟩, ⟨false, 2868852227155374⟩⟩, ⟨⟨false, 38022260268884⟩, ⟨false, 38022260268887⟩⟩⟩, ⟨⟨⟨false, 1134709481330436990⟩, ⟨false, 1134709481330436997⟩⟩, ⟨⟨true, 204113666283584582⟩, ⟨true, 204113666283584574⟩⟩⟩,
   ⟨false, 554652776685109248⟩, ⟨false, 394865111526801408⟩, ⟨false, 197432555763400704⟩,
   ⟨false, 124285⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1655072863058657280⟩, ⟨false, 1655072863058657280⟩⟩, ⟨false, 2837451497490228⟩, ⟨false, 1099671190284971⟩,
   ⟨⟨⟨false, 2833191608030599⟩, ⟨false, 2833191608030602⟩⟩, ⟨⟨false, 155423012432570⟩, ⟨false, 155423012432573⟩⟩⟩, ⟨⟨⟨false, 1134409269398038343⟩, ⟨false, 1134409269398038350⟩⟩, ⟨⟨true, 205775618790771066⟩, ⟨true, 205775618790771058⟩⟩⟩,
   ⟨false, 568460933332992000⟩, ⟨false, 408026158202880000⟩, ⟨false, 204013079101440000⟩,
   ⟨false, 169703⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1668583661940768768⟩, ⟨false, 1668583661940768768⟩⟩, ⟨false, 2806149310798067⟩, ⟨false, 1104736164686507⟩,
   ⟨⟨⟨false, 2793127183783460⟩, ⟨false, 2793127183783462⟩⟩, ⟨⟨false, 270026831448429⟩, ⟨false, 270026831448432⟩⟩⟩, ⟨⟨⟨false, 1134106623287859793⟩, ⟨false, 1134106623287859800⟩⟩, ⟨⟨true, 207437129751460693⟩, ⟨true, 207437129751460685⟩⟩⟩,
   ⟨false, 582496379650179072⟩, ⟨false, 421513493477326848⟩, ⟨false, 210756746738663424⟩,
   ⟨false, 231133⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1682094460822880256⟩, ⟨false, 1682094460822880256⟩⟩, ⟨false, 2775188513050496⟩, ⟨false, 1109670947891883⟩,
   ⟨⟨⟨false, 2748816055986368⟩, ⟨false, 2748816055986371⟩⟩, ⟨⟨false, 381682555690728⟩, ⟨false, 381682555690731⟩⟩⟩, ⟨⟨⟨false, 1133801543649309329⟩, ⟨false, 1133801543649309336⟩⟩, ⟨⟨true, 209098195600438358⟩, ⟨true, 209098195600438350⟩⟩⟩,
   ⟨false, 596760971062542336⟩, ⟨false, 435332466195038208⟩, ⟨false, 217666233097519104⟩,
   ⟨false, 314017⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1695605259704991744⟩, ⟨false, 1695605259704991744⟩⟩, ⟨false, 2744560292950952⟩, ⟨false, 1114473929288363⟩,
   ⟨⟨⟨false, 2700420268594773⟩, ⟨false, 2700420268594775⟩⟩, ⟨⟨false, 490246442725855⟩, ⟨false, 490246442725858⟩⟩⟩, ⟨⟨⟨false, 1133494031137016715⟩, ⟨false, 1133494031137016722⟩⟩, ⟨⟨true, 210758812773444062⟩, ⟨true, 210758812773444054⟩⟩⟩,
   ⟨false, 611256562995953664⟩, ⟨false, 449488468687454208⟩, ⟨false, 224744234343727104⟩,
   ⟨false, 425578⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1709116058587103232⟩, ⟨false, 1709116058587103232⟩⟩, ⟨false, 2714256122474464⟩, ⟨false, 1119143498263211⟩,
   ⟨⟨⟨false, 2648106487605862⟩, ⟨false, 2648106487605865⟩⟩, ⟨⟨false, 595582344171674⟩, ⟨false, 595582344171677⟩⟩⟩, ⟨⟨⟨false, 1133184086410832100⟩, ⟨false, 1133184086410832107⟩⟩, ⟨⟨true, 212418977707180562⟩, ⟨true, 212418977707180554⟩⟩⟩,
   ⟨false, 625985010876284928⟩, ⟨false, 463986936772558848⟩, ⟨false, 231993468386279424⟩,
   ⟨false, 575384⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1722626857469214720⟩, ⟨false, 1722626857469214720⟩⟩, ⟨false, 2684267745504118⟩, ⟨false, 1123678044203691⟩,
   ⟨⟨⟨false, 2592045673192711⟩, ⟨false, 2592045673192713⟩⟩, ⟨⟨false, 697561866529913⟩, ⟨false, 697561866529916⟩⟩⟩, ⟨⟨⟨false, 1132871710135824599⟩, ⟨false, 1132871710135824606⟩⟩, ⟨⟨true, 214078686839321013⟩, ⟨true, 214078686839321005⟩⟩⟩,
   ⟨false, 640948170129408000⟩, ⟨false, 478833349754880000⟩, ⟨false, 239416674877440000⟩,
   ⟨false, 776077⟩, ⟨false, 1⟩⟩
]

def n4NodeChunk08 : List N4NodeConst := [
  ⟨⟨⟨false, 1736137656351326208⟩, ⟨false, 1736137656351326208⟩⟩, ⟨false, 2654587167005382⟩, ⟨false, 1128075956497067⟩,
   ⟨⟨⟨false, 2532412744987529⟩, ⟨false, 2532412744987531⟩⟩, ⟨⟨false, 796064517645130⟩, ⟨false, 796064517645133⟩⟩⟩, ⟨⟨⟨false, 1132556902982280856⟩, ⟨false, 1132556902982280863⟩⟩, ⟨⟨true, 215737936608516616⟩, ⟨true, 215737936608516608⟩⟩⟩,
   ⟨false, 656147896181194752⟩, ⟨false, 494033230425489408⟩, ⟨false, 247016615212744704⟩,
   ⟨false, 1044327⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1749648455233437696⟩, ⟨false, 1749648455233437696⟩⟩, ⟨false, 2625206642702929⟩, ⟨false, 1132335624530603⟩,
   ⟨⟨⟨false, 2469386241201264⟩, ⟨false, 2469386241201266⟩⟩, ⟨⟨false, 890977838477025⟩, ⟨false, 890977838477028⟩⟩⟩, ⟨⟨⟨false, 1132239665625703622⟩, ⟨false, 1132239665625703629⟩⟩, ⟨⟨true, 217396723454404255⟩, ⟨true, 217396723454404247⟩⟩⟩,
   ⟨false, 671586044457517056⟩, ⟨false, 509592145062002688⟩, ⟨false, 254796072531001344⟩,
   ⟨false, 1402067⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1763159254115549184⟩, ⟨false, 1763159254115549184⟩⟩, ⟨false, 2596118669240572⟩, ⟨false, 1136455437691563⟩,
   ⟨⟨⟨false, 2403147972278829⟩, ⟨false, 2403147972278831⟩⟩, ⟨⟨false, 982197519906666⟩, ⟨false, 982197519906669⟩⟩⟩, ⟨⟨⟨false, 1131919998746810292⟩, ⟨false, 1131919998746810299⟩⟩, ⟨⟨true, 219055043817614141⟩, ⟨true, 219055043817614133⟩⟩⟩,
   ⟨false, 687264470384246784⟩, ⟨false, 525515703428579328⟩, ⟨false, 262757851714289664⟩,
   ⟨false, 1878092⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1776670052997660672⟩, ⟨false, 1776670052997660672⟩⟩, ⟨false, 2567315974790593⟩, ⟨false, 1140433785367211⟩,
   ⟨⟨⟨false, 2333882669799828⟩, ⟨false, 2333882669799830⟩⟩, ⟨⟨false, 1069627504331397⟩, ⟨false, 1069627504331401⟩⟩⟩, ⟨⟨⟨false, 1131597903031531452⟩, ⟨false, 1131597903031531459⟩⟩, ⟨⟨true, 220712894139777449⟩, ⟨true, 220712894139777441⟩⟩⟩,
   ⟨false, 703185029387255808⟩, ⟨false, 541809558775922688⟩, ⟨false, 270904779387961344⟩,
   ⟨false, 2510129⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1790180851879772160⟩, ⟨false, 1790180851879772160⟩⟩, ⟨false, 2538791510095111⟩, ⟨false, 1144269056944811⟩,
   ⟨⟨⟨false, 2261777631343705⟩, ⟨false, 2261777631343707⟩⟩, ⟨⟨false, 1153180071837606⟩, ⟨false, 1153180071837609⟩⟩⟩, ⟨⟨⟨false, 1131273379171009401⟩, ⟨false, 1131273379171009408⟩⟩, ⟨⟨true, 222370270863533951⟩, ⟨true, 222370270863533943⟩⟩⟩,
   ⟨false, 719349576892416000⟩, ⟨false, 558479407841280000⟩, ⟨false, 279239703920640000⟩,
   ⟨false, 3347502⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1803691650761883648⟩, ⟨false, 1803691650761883648⟩⟩, ⟨false, 2510538439912218⟩, ⟨false, 1147959641811627⟩,
   ⟨⟨⟨false, 2187022362045736⟩, ⟨false, 2187022362045738⟩⟩, ⟨⟨false, 1232775910775402⟩, ⟨false, 1232775910775406⟩⟩⟩, ⟨⟨⟨false, 1130946427861596677⟩, ⟨false, 1130946427861596684⟩⟩, ⟨⟨true, 224027170432539651⟩, ⟨true, 224027170432539643⟩⟩⟩,
   ⟨false, 735759968325599232⟩, ⟨false, 575530990848442368⟩, ⟨false, 287765495424221184⟩,
   ⟨false, 4454567⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1817202449643995136⟩, ⟨false, 1817202449643995136⟩⟩, ⟨false, 2482550134848308⟩, ⟨false, 1151503929354923⟩,
   ⟨⟨⟨false, 2109808213576264⟩, ⟨false, 2109808213576266⟩⟩, ⟨⟨false, 1308344172594160⟩, ⟨false, 1308344172594163⟩⟩⟩, ⟨⟨⟨false, 1130617049804854553⟩, ⟨false, 1130617049804854560⟩⟩, ⟨⟨true, 225683589291474418⟩, ⟨true, 225683589291474410⟩⟩⟩,
   ⟨false, 752418059112677376⟩, ⟨false, 592970091507744768⟩, ⟨false, 296485045753872384⟩,
   ⟨false, 5915129⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1830713248526106624⟩, ⟨false, 1830713248526106624⟩⟩, ⟨false, 2454820163555183⟩, ⟨false, 1154900308961963⟩,
   ⟨⟨⟨false, 2030328021279963⟩, ⟨false, 2030328021279965⟩⟩, ⟨⟨false, 1379822510833038⟩, ⟨false, 1379822510833041⟩⟩⟩, ⟨⟨⟨false, 1130285245707551534⟩, ⟨false, 1130285245707551541⟩⟩, ⟨⟨true, 227339523886049608⟩, ⟨true, 227339523886049600⟩⟩⟩,
   ⟨false, 769325704679522304⟩, ⟨false, 610802537016066048⟩, ⟨false, 305401268508033024⟩,
   ⟨false, 7838097⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1844224047408218112⟩, ⟨false, 1844224047408218112⟩⟩, ⟨false, 2427342285272882⟩, ⟨false, 1158147170020011⟩,
   ⟨⟨⟨false, 1948775740214715⟩, ⟨false, 1948775740214717⟩⟩, ⟨⟨false, 1447157104195782⟩, ⟨false, 1447157104195785⟩⟩⟩, ⟨⟨⟨false, 1129951016281661850⟩, ⟨false, 1129951016281661857⟩⟩, ⟨⟨true, 228994970663015703⟩, ⟨true, 228994970663015695⟩⟩⟩,
   ⟨false, 786484760452005888⟩, ⟨false, 629034198056828928⟩, ⟨false, 314517099028414464⟩,
   ⟨false, 10364734⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1857734846290329600⟩, ⟨false, 1857734846290329600⟩⟩, ⟨false, 2400110442703463⟩, ⟨false, 1161242901916331⟩,
   ⟨⟨⟨false, 1865346080830951⟩, ⟨false, 1865346080830953⟩⟩, ⟨⟨false, 1510302663674304⟩, ⟨false, 1510302663674308⟩⟩⟩, ⟨⟨⟨false, 1129614362244363913⟩, ⟨false, 1129614362244363920⟩⟩, ⟨⟨true, 230649926070169916⟩, ⟨true, 230649926070169908⟩⟩⟩,
   ⟨false, 803897081856000000⟩, ⟨false, 647670988800000000⟩, ⟨false, 323835494400000000⟩,
   ⟨false, 13677916⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1871245645172441088⟩, ⟨false, 1871245645172441088⟩⟩, ⟨false, 2373118755192366⟩, ⟨false, 1164185894038187⟩,
   ⟨⟨⟨false, 1780234145031928⟩, ⟨false, 1780234145031930⟩⟩, ⟨⟨false, 1569222423720732⟩, ⟨false, 1569222423720735⟩⟩⟩, ⟨⟨⟨false, 1129275284318038792⟩, ⟨false, 1129275284318038799⟩⟩, ⟨⟨true, 232304386556363838⟩, ⟨true, 232304386556363830⟩⟩⟩,
   ⟨false, 821564524317376512⟩, ⟨false, 666718866902089728⟩, ⟨false, 333359433451044864⟩,
   ⟨false, 18013943⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1884756444054552576⟩, ⟨false, 1884756444054552576⟩⟩, ⟨false, 2346361512211383⟩, ⟨false, 1166974535772843⟩,
   ⟨⟨⟨false, 1693635063353513⟩, ⟨false, 1693635063353515⟩⟩, ⟨⟨false, 1623888117502554⟩, ⟨false, 1623888117502557⟩⟩⟩, ⟨⟨⟨false, 1128933783230268650⟩, ⟨false, 1128933783230268657⟩⟩, ⟨⟨true, 233958348571511037⟩, ⟨true, 233958348571511029⟩⟩⟩,
   ⟨false, 839488943262007296⟩, ⟨false, 686183833506152448⟩, ⟨false, 343091916753076224⟩,
   ⟨false, 23677579⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1898267242936664064⟩, ⟨false, 1898267242936664064⟩⟩, ⟨false, 2319833167117535⟩, ⟨false, 1169607216507563⟩,
   ⟨⟨⟨false, 1605743633998490⟩, ⟨false, 1605743633998493⟩⟩, ⟨⟨false, 1674279936310410⟩, ⟨false, 1674279936310413⟩⟩⟩, ⟨⟨⟨false, 1128589859713835194⟩, ⟨false, 1128589859713835201⟩⟩, ⟨⟨true, 235611808566594687⟩, ⟨true, 235611808566594679⟩⟩⟩,
   ⟨false, 857672194115764224⟩, ⟨false, 706071933241786368⟩, ⟨false, 353035966620893184⟩,
   ⟨false, 31061163⟩, ⟨false, 1⟩⟩,
  ⟨⟨⟨false, 1911778041818775552⟩, ⟨false, 1911778041818775552⟩⟩, ⟨false, 2293528331182897⟩, ⟨false, 1172082325629611⟩,
   ⟨⟨⟨false, 1516753964455398⟩, ⟨false, 1516753964455400⟩⟩, ⟨⟨false, 1720386473222544⟩, ⟨false, 1720386473222547⟩⟩⟩, ⟨⟨⟨false, 1128243514506718099⟩, ⟨false, 1128243514506718106⟩⟩, ⟨⟨true, 237264762993675175⟩, ⟨true, 237264762993675167⟩⟩⟩,
   ⟨false, 876116132304519168⟩, ⟨false, 726389254225133568⟩, ⟨false, 363194627112566784⟩,
   ⟨false, 40668870⟩, ⟨false, 2⟩⟩,
  ⟨⟨⟨false, 1925288840700887040⟩, ⟨false, 1925288840700887040⟩⟩, ⟨false, 2267441767876504⟩, ⟨false, 1174398252526251⟩,
   ⟨⟨⟨false, 1426859116425195⟩, ⟨false, 1426859116425197⟩⟩, ⟨⟨false, 1762204651164209⟩, ⟨false, 1762204651164212⟩⟩⟩, ⟨⟨⟨false, 1127894748352093419⟩, ⟨false, 1127894748352093426⟩⟩, ⟨⟨true, 238917208305897728⟩, ⟨true, 238917208305897720⟩⟩⟩,
   ⟨false, 894822613254144000⟩, ⟨false, 747141928058880000⟩, ⟨false, 373570964029440000⟩,
   ⟨false, 53147426⟩, ⟨false, 2⟩⟩,
  ⟨⟨⟨false, 1938799639582998528⟩, ⟨false, 1938799639582998528⟩⟩, ⟨false, 2241568387388321⟩, ⟨false, 1176553386584747⟩,
   ⟨⟨⟨false, 1336250754770935⟩, ⟨false, 1336250754770937⟩⟩, ⟨⟨false, 1799739635534108⟩, ⟨false, 1799739635534111⟩⟩⟩, ⟨⟨⟨false, 1127543561998331999⟩, ⟨false, 1127543561998332006⟩⟩, ⟨⟨true, 240569140957500005⟩, ⟨true, 240569140957499997⟩⟩⟩,
   ⟨false, 913793492390510592⟩, ⟨false, 768336129832255488⟩, ⟨false, 384168064916127744⟩,
   ⟨false, 69324961⟩, ⟨false, 3⟩⟩
]

def n4NodeChunk09 : List N4NodeConst := [
  ⟨⟨⟨false, 1952310438465110016⟩, ⟨false, 1952310438465110016⟩⟩, ⟨false, 2215903241383052⟩, ⟨false, 1178546117192363⟩,
   ⟨⟨⟨false, 1245118801195897⟩, ⟨false, 1245118801195899⟩⟩, ⟨⟨false, 1833004731603325⟩, ⟨false, 1833004731603328⟩⟩⟩, ⟨⟨⟨false, 1127189956198997872⟩, ⟨false, 1127189956198997879⟩⟩, ⟨⟨true, 242220557403819722⟩, ⟨true, 242220557403819714⟩⟩⟩,
   ⟨false, 933030625139490816⟩, ⟨false, 789978078121033728⟩, ⟨false, 394989039060516864⟩,
   ⟨false, 90260053⟩, ⟨false, 3⟩⟩,
  ⟨⟨⟨false, 1965821237347221504⟩, ⟨false, 1965821237347221504⟩⟩, ⟨false, 2190441517972120⟩, ⟨false, 1180374833736363⟩,
   ⟨⟨⟨false, 1153651093344422⟩, ⟨false, 1153651093344425⟩⟩, ⟨⟨false, 1862021266924944⟩, ⟨false, 1862021266924947⟩⟩⟩, ⟨⟨⟨false, 1126833931712846628⟩, ⟨false, 1126833931712846635⟩⟩, ⟨⟨true, 243871454101302249⟩, ⟨true, 243871454101302241⟩⟩⟩,
   ⟨false, 952535866926956544⟩, ⟨false, 812074034987532288⟩, ⟨false, 406037017493766144⟩,
   ⟨false, 117303545⟩, ⟨false, 5⟩⟩,
  ⟨⟨⟨false, 1979332036229332992⟩, ⟨false, 1979332036229332992⟩⟩, ⟨false, 2165178536893671⟩, ⟨false, 1182037925604011⟩,
   ⟨⟨⟨false, 1062033050007038⟩, ⟨false, 1062033050007041⟩⟩, ⟨⟨false, 1886818459024865⟩, ⟨false, 1886818459024868⟩⟩⟩, ⟨⟨⟨false, 1126475489303823799⟩, ⟨false, 1126475489303823806⟩⟩, ⟨⟨true, 245521827507508216⟩, ⟨true, 245521827507508208⟩⟩⟩,
   ⟨false, 972311073178779648⟩, ⟨false, 834630305980612608⟩, ⟨false, 417315152990306304⟩,
   ⟨false, 152176338⟩, ⟨false, 6⟩⟩,
  ⟨⟨⟨false, 1992842835111444480⟩, ⟨false, 1992842835111444480⟩⟩, ⟨false, 2140109744890691⟩, ⟨false, 1183533782182571⟩,
   ⟨⟨⟨false, 970447343097307⟩, ⟨false, 970447343097310⟩⟩, ⟨⟨false, 1907433268675710⟩, ⟨false, 1907433268675713⟩⟩⟩, ⟨⟨⟨false, 1126114629741063219⟩, ⟨false, 1126114629741063226⟩⟩, ⟨⟨true, 247171674081121113⟩, ⟨true, 247171674081121105⟩⟩⟩,
   ⟨false, 992358099320832000⟩, ⟨false, 857653240135680000⟩, ⟨false, 428826620067840000⟩,
   ⟨false, 197067117⟩, ⟨false, 8⟩⟩,
  ⟨⟨⟨false, 2006353633993555968⟩, ⟨false, 2006353633993555968⟩⟩, ⟨false, 2115230711278234⟩, ⟨false, 1184860792859307⟩,
   ⟨⟨⟨false, 879073577052300⟩, ⟨false, 879073577052304⟩⟩, ⟨⟨false, 1923910239086655⟩, ⟨false, 1923910239086658⟩⟩⟩, ⟨⟨⟨false, 1125751353798885368⟩, ⟨false, 1125751353798885375⟩⟩, ⟨⟨true, 248820990281954890⟩, ⟨true, 248820990281954882⟩⟩⟩,
   ⟨false, 1012678800778985472⟩, ⟨false, 881149229974683648⟩, ⟨false, 440574614987341824⟩,
   ⟨false, 254754949⟩, ⟨false, 11⟩⟩,
  ⟨⟨⟨false, 2019864432875667456⟩, ⟨false, 2019864432875667456⟩⟩, ⟨false, 2090537123689057⟩, ⟨false, 1186017347021483⟩,
   ⟨⟨⟨false, 788087976291666⟩, ⟨false, 788087976291669⟩⟩, ⟨⟨false, 1936301321371905⟩, ⟨false, 1936301321371908⟩⟩⟩, ⟨⟨⟨false, 1125385662256795709⟩, ⟨false, 1125385662256795716⟩⟩, ⟨⟨true, 250469772570961556⟩, ⟨true, 250469772570961548⟩⟩⟩,
   ⟨false, 1033275032979111936⟩, ⟨false, 905124711506116608⟩, ⟨false, 452562355753058304⟩,
   ⟨false, 328762831⟩, ⟨false, 15⟩⟩,
  ⟨⟨⟨false, 2033375231757778944⟩, ⟨false, 2033375231757778944⟩⟩, ⟨false, 2066024783992250⟩, ⟨false, 1187001834056363⟩,
   ⟨⟨⟨false, 697663081351978⟩, ⟨false, 697663081351981⟩⟩, ⟨⟨false, 1944665686689726⟩, ⟨false, 1944665686689728⟩⟩⟩, ⟨⟨⟨false, 1125017555899483023⟩, ⟨false, 1125017555899483030⟩⟩, ⟨⟨true, 252118017410238767⟩, ⟨true, 252118017410238759⟩⟩⟩,
   ⟨false, 1054148651347083264⟩, ⟨false, 929586164225015808⟩, ⟨false, 464793082112507904⟩,
   ⟨false, 423549710⟩, ⟨false, 21⟩⟩,
  ⟨⟨⟨false, 2046886030639890432⟩, ⟨false, 2046886030639890432⟩⟩, ⟨false, 2041689604373160⟩, ⟨false, 1187812643351211⟩,
   ⟨⟨⟨false, 607967454293488⟩, ⟨false, 607967454293491⟩⟩, ⟨⟨false, 1949069525472158⟩, ⟨false, 1949069525472161⟩⟩⟩, ⟨⟨⟨false, 1124647035516817722⟩, ⟨false, 1124647035516817729⟩⟩, ⟨⟨true, 253765721263037420⟩, ⟨true, 253765721263037412⟩⟩⟩,
   ⟨false, 1075301511308771328⟩, ⟨false, 954540111112962048⟩, ⟨false, 477270055556481024⟩,
   ⟨false, 544750250⟩, ⟨false, 29⟩⟩,
  ⟨⟨⟨false, 2060396829522001920⟩, ⟨false, 2060396829522001920⟩⟩, ⟨false, 2017527603569838⟩, ⟨false, 1188448164293291⟩,
   ⟨⟨⟨false, 519165393955546⟩, ⟨false, 519165393955548⟩⟩, ⟨⟨false, 1949585834192752⟩, ⟨false, 1949585834192754⟩⟩⟩, ⟨⟨⟨false, 1124274101903850153⟩, ⟨false, 1124274101903850160⟩⟩, ⟨⟨true, 255412880593769250⟩, ⟨true, 255412880593769242⟩⟩⟩,
   ⟨false, 1096735468290048000⟩, ⟨false, 979993118638080000⟩, ⟨false, 489996559319040000⟩,
   ⟨false, 699473798⟩, ⟨false, 39⟩⟩,
  ⟨⟨⟨false, 2073907628404113408⟩, ⟨false, 2073907628404113408⟩⟩, ⟨false, 1993534903259931⟩, ⟨false, 1188906786269867⟩,
   ⟨⟨⟨false, 431416661614900⟩, ⟨false, 431416661614903⟩⟩, ⟨⟨false, 1946294190145902⟩, ⟨false, 1946294190145904⟩⟩⟩, ⟨⟨⟨false, 1123898755860808890⟩, ⟨false, 1123898755860808897⟩⟩, ⟨⟨true, 257059491868014401⟩, ⟨true, 257059491868014393⟩⟩⟩,
   ⟨false, 1118452377716785152⟩, ⟨false, 1005951796755038208⟩, ⟨false, 502975898377519104⟩,
   ⟨false, 896676573⟩, ⟨false, 53⟩⟩,
  ⟨⟨⟨false, 2087418427286224896⟩, ⟨false, 2087418427286224896⟩⟩, ⟨false, 1969707724584558⟩, ⟨false, 1189186898668203⟩,
   ⟨⟨⟨false, 344876217577865⟩, ⟨false, 344876217577868⟩⟩, ⟨⟨false, 1939280514736471⟩, ⟨false, 1939280514736474⟩⟩⟩, ⟨⟨⟨false, 1123520998193099021⟩, ⟨false, 1123520998193099028⟩⟩, ⟨⟨true, 258705551552529021⟩, ⟨true, 258705551552529013⟩⟩⟩,
   ⟨false, 1140454095014854656⟩, ⟨false, 1032422798905049088⟩, ⟨false, 516211399452524544⟩,
   ⟨false, 1147624400⟩, ⟨false, 73⟩⟩,
  ⟨⟨⟨false, 2100929226168336384⟩, ⟨false, 2100929226168336384⟩⟩, ⟨false, 1946042384812607⟩, ⟨false, 1189286890875563⟩,
   ⟨⟨⟨false, 259693969212997⟩, ⟨false, 259693969213000⟩⟩, ⟨⟨false, 1928636825802358⟩, ⟨false, 1928636825802361⟩⟩⟩, ⟨⟨⟨false, 1123140829711300421⟩, ⟨false, 1123140829711300428⟩⟩, ⟨⟨true, 260351056115252844⟩, ⟨true, 260351056115252836⟩⟩⟩,
   ⟨false, 1162742475610128384⟩, ⟨false, 1059412822015868928⟩, ⟨false, 529706411007934464⟩,
   ⟨false, 1466467148⟩, ⟨false, 99⟩⟩,
  ⟨⟨⟨false, 2114440025050447872⟩, ⟨false, 2114440025050447872⟩⟩, ⟨false, 1922535294130713⟩, ⟨false, 1189205152279211⟩,
   ⟨⟨⟨false, 176014530905533⟩, ⟨false, 176014530905536⟩⟩, ⟨⟨false, 1914460979515490⟩, ⟨false, 1914460979515493⟩⟩⟩, ⟨⟨⟨false, 1122758251231166005⟩, ⟨false, 1122758251231166012⟩⟩, ⟨⟨true, 261996002025316763⟩, ⟨true, 261996002025316755⟩⟩⟩,
   ⟨false, 1185319374928478208⟩, ⟨false, 1086928606501797888⟩, ⟨false, 543464303250898944⟩,
   ⟨false, 1870950864⟩, ⟨false, 134⟩⟩,
  ⟨⟨⟨false, 2127950823932559360⟩, ⟨false, 2127950823932559360⟩⟩, ⟨false, 1899182952557269⟩, ⟨false, 1188940072266411⟩,
   ⟨⟨⟨false, 93976996388401⟩, ⟨false, 93976996388403⟩⟩, ⟨⟨false, 1896856402428255⟩, ⟨false, 1896856402428257⟩⟩⟩, ⟨⟨⟨false, 1122373263573619986⟩, ⟨false, 1122373263573619993⟩⟩, ⟨⟨true, 263640385753050409⟩, ⟨true, 263640385753050401⟩⟩⟩,
   ⟨false, 1208186648395776000⟩, ⟨false, 1114976936263680000⟩, ⟨false, 557488468131840000⟩,
   ⟨false, 2383299376⟩, ⟨false, 182⟩⟩,
  ⟨⟨⟨false, 2141461622814670848⟩, ⟨false, 2141461622814670848⟩⟩, ⟨false, 1875981946975130⟩, ⟨false, 1188490040224427⟩,
   ⟨⟨⟨false, 13714723877276⟩, ⟨false, 13714723877279⟩⟩, ⟨⟨false, 1875931814252689⟩, ⟨false, 1875931814252692⟩⟩⟩, ⟨⟨⟨false, 1121985867564756109⟩, ⟨false, 1121985867564756116⟩⟩, ⟨⟨true, 265284203769989727⟩, ⟨true, 265284203769989719⟩⟩⟩,
   ⟨false, 1231346151437893632⟩, ⟨false, 1143564638688903168⟩, ⟨false, 571782319344451584⟩,
   ⟨false, 3031304188⟩, ⟨false, 247⟩⟩,
  ⟨⟨⟨false, 2154972421696782336⟩, ⟨false, 2154972421696782336⟩⟩, ⟨false, 1852928948276352⟩, ⟨false, 1187853445540523⟩,
   ⟨⟨⟨true, 64644865591081⟩, ⟨true, 64644865591078⟩⟩, ⟨⟨false, 1851800941978692⟩, ⟨false, 1851800941978695⟩⟩⟩, ⟨⟨⟨false, 1121596064035835878⟩, ⟨false, 1121596064035835885⟩⟩, ⟨⟨true, 266927452548884544⟩, ⟨true, 266927452548884536⟩⟩⟩,
   ⟨false, 1254799739480702976⟩, ⟨false, 1172698584651399168⟩, ⟨false, 586349292325699584⟩,
   ⟨false, 3849670077⟩, ⟨false, 333⟩⟩
]

def n4NodeChunk10 : List N4NodeConst := [
  ⟨⟨⟨false, 2168483220578893824⟩, ⟨false, 2168483220578893824⟩⟩, ⟨false, 1830020708613734⟩, ⟨false, 1187028677601963⟩,
   ⟨⟨⟨true, 140980476247086⟩, ⟨true, 140980476247083⟩⟩, ⟨⟨false, 1824582225955129⟩, ⟨false, 1824582225955131⟩⟩⟩, ⟨⟨⟨false, 1121203853823286776⟩, ⟨false, 1121203853823286783⟩⟩, ⟨⟨true, 268570128563706141⟩, ⟨true, 268570128563706133⟩⟩⟩,
   ⟨false, 1278549267950075904⟩, ⟨false, 1202385688511643648⟩, ⟨false, 601192844255821824⟩,
   ⟨false, 4881674145⟩, ⟨false, 450⟩⟩,
  ⟨⟨⟨false, 2181994019461005312⟩, ⟨false, 2181994019461005312⟩⟩, ⟨false, 1807254058755275⟩, ⟨false, 1186014125796011⟩,
   ⟨⟨⟨true, 215177111762879⟩, ⟨true, 215177111762876⟩⟩, ⟨⟨false, 1794398518573930⟩, ⟨false, 1794398518573932⟩⟩⟩, ⟨⟨⟨false, 1120809237768700466⟩, ⟨false, 1120809237768700473⟩⟩, ⟨⟨true, 270212228289654814⟩, ⟨true, 270212228289654806⟩⟩⟩,
   ⟨false, 1302596592271884288⟩, ⟨false, 1232632908116656128⟩, ⟨false, 616316454058328064⟩,
   ⟨false, 6181208651⟩, ⟨false, 606⟩⟩,
  ⟨⟨⟨false, 2195504818343116800⟩, ⟨false, 2195504818343116800⟩⟩, ⟨false, 1784625905539186⟩, ⟨false, 1184808179509931⟩,
   ⟨⟨⟨true, 287126235203368⟩, ⟨true, 287126235203365⟩⟩, ⟨⟨false, 1761376776212024⟩, ⟨false, 1761376776212026⟩⟩⟩, ⟨⟨⟨false, 1120412216718830990⟩, ⟨false, 1120412216718830997⟩⟩, ⟨⟨true, 271853748203167443⟩, ⟨true, 271853748203167435⟩⟩⟩,
   ⟨false, 1326943567872000000⟩, ⟨false, 1263447244800000000⟩, ⟨false, 631723622400000000⟩,
   ⟨false, 7815293139⟩, ⟨false, 814⟩⟩,
  ⟨⟨⟨false, 2209015617225228288⟩, ⟨false, 2209015617225228288⟩⟩, ⟨false, 1762133229419697⟩, ⟨false, 1183409228130987⟩,
   ⟨⟨⟨true, 356725914475208⟩, ⟨true, 356725914475204⟩⟩, ⟨⟨false, 1725647745099321⟩, ⟨false, 1725647745099324⟩⟩⟩, ⟨⟨⟨false, 1120012791525592943⟩, ⟨false, 1120012791525592950⟩⟩, ⟨⟨true, 273494684781925051⟩, ⟨true, 273494684781925043⟩⟩⟩,
   ⟨false, 1351592050176294912⟩, ⟨false, 1294835743381782528⟩, ⟨false, 647417871690891264⟩,
   ⟨false, 9867159676⟩, ⟨false, 1093⟩⟩,
  ⟨⟨⟨false, 2222526416107339776⟩, ⟨false, 2222526416107339776⟩⟩, ⟨false, 1739773082104873⟩, ⟨false, 1181815661046443⟩,
   ⟨⟨⟨true, 423880953026797⟩, ⟨true, 423880953026793⟩⟩, ⟨⟨false, 1687345641792756⟩, ⟨false, 1687345641792758⟩⟩⟩, ⟨⟨⟨false, 1119610963046059659⟩, ⟨false, 1119610963046059666⟩⟩, ⟨⟨true, 275135034504860358⟩, ⟨true, 275135034504860350⟩⟩⟩,
   ⟨false, 1376543894610640896⟩, ⟨false, 1326805492168654848⟩, ⟨false, 663402746084327424⟩,
   ⟨false, 12440037148⟩, ⟨false, 1465⟩⟩,
  ⟨⟨⟨false, 2236037214989451264⟩, ⟨false, 2236037214989451264⟩⟩, ⟨false, 1717542584279847⟩, ⟨false, 1180025867643563⟩,
   ⟨⟨⟨true, 488503005584673⟩, ⟨true, 488503005584670⟩⟩, ⟨⟨false, 1646607828946759⟩, ⟨false, 1646607828946761⟩⟩⟩, ⟨⟨⟨false, 1119206732142461357⟩, ⟨false, 1119206732142461364⟩⟩, ⟨⟨true, 276774793852165343⟩, ⟨true, 276774793852165335⟩⟩⟩,
   ⟨false, 1401800956600909824⟩, ⟨false, 1359363622953811968⟩, ⟨false, 679681811476905984⟩,
   ⟨false, 15661787193⟩, ⟨false, 1959⟩⟩,
  ⟨⟨⟨false, 2249548013871562752⟩, ⟨false, 2249548013871562752⟩⟩, ⟨false, 1695438923413116⟩, ⟨false, 1178038237309611⟩,
   ⟨⟨⟨true, 550510678744281⟩, ⟨true, 550510678744278⟩⟩, ⟨⟨false, 1603574487079332⟩, ⟨false, 1603574487079334⟩⟩⟩, ⟨⟨⟨false, 1118800099682183302⟩, ⟨false, 1118800099682183309⟩⟩, ⟨⟨true, 278413959305298795⟩, ⟨true, 278413959305298787⟩⟩⟩,
   ⟨false, 1427365091572973568⟩, ⟨false, 1392517311016992768⟩, ⟨false, 696258655508496384⟩,
   ⟨false, 19690576355⟩, ⟨false, 2616⟩⟩,
  ⟨⟨⟨false, 2263058812753674240⟩, ⟨false, 2263058812753674240⟩⟩, ⟨false, 1673459351640320⟩, ⟨false, 1175851159431851⟩,
   ⟨⟨⟨true, 609829616266102⟩, ⟨true, 609829616266099⟩⟩, ⟨⟨false, 1558388283040139⟩, ⟨false, 1558388283040141⟩⟩⟩, ⟨⟨⟨false, 1118391066537763939⟩, ⟨false, 1118391066537763946⟩⟩, ⟨⟨true, 280052527346993854⟩, ⟨true, 280052527346993846⟩⟩⟩,
   ⟨false, 1453238154952704000⟩, ⟨false, 1426273775124480000⟩, ⟨false, 713136887562240000⟩,
   ⟨false, 24721807622⟩, ⟨false, 3487⟩⟩,
  ⟨⟨⟨false, 2276569611635785728⟩, ⟨false, 2276569611635785728⟩⟩, ⟨false, 1651601183726250⟩, ⟨false, 1173463023397547⟩,
   ⟨⟨⟨true, 666392568961410⟩, ⟨true, 666392568961407⟩⟩, ⟨⟨false, 1511194035892750⟩, ⟨false, 1511194035892752⟩⟩⟩, ⟨⟨⟨false, 1117979633586893021⟩, ⟨false, 1117979633586893028⟩⟩, ⟨⟨true, 281690494461265572⟩, ⟨true, 281690494461265564⟩⟩⟩,
   ⟨false, 1479422002165972992⟩, ⟨false, 1460640277529100288⟩, ⟨false, 730320138764550144⟩,
   ⟨false, 30996580681⟩, ⟨false, 4640⟩⟩,
  ⟨⟨⟨false, 2290080410517897216⟩, ⟨false, 2290080410517897216⟩⟩, ⟨false, 1629861795095141⟩, ⟨false, 1170872218593963⟩,
   ⟨⟨⟨true, 720139449085387⟩, ⟨true, 720139449085384⟩⟩, ⟨⟨false, 1462138380927291⟩, ⟨false, 1462138380927294⟩⟩⟩, ⟨⟨⟨false, 1117565801712409726⟩, ⟨false, 1117565801712409733⟩⟩, ⟨⟨true, 283327857133418450⟩, ⟨true, 283327857133418442⟩⟩⟩,
   ⟨false, 1505918488638652416⟩, ⟨false, 1495624123970224128⟩, ⟨false, 747812061985112064⟩,
   ⟨false, 38812005733⟩, ⟨false, 6163⟩⟩,
  ⟨⟨⟨false, 2303591209400008704⟩, ⟨false, 2303591209400008704⟩⟩, ⟨false, 1608238619935029⟩, ⟨false, 1168077134408363⟩,
   ⟨⟨⟨true, 771017369188936⟩, ⟨true, 771017369188933⟩⟩, ⟨⟨false, 1411369432522328⟩, ⟨false, 1411369432522330⟩⟩⟩, ⟨⟨⟨false, 1117149571802300759⟩, ⟨false, 1117149571802300766⟩⟩, ⟨⟨true, 284964611850053980⟩, ⟨true, 284964611850053972⟩⟩⟩,
   ⟨false, 1532729469796614144⟩, ⟨false, 1531232663673765888⟩, ⟨false, 765616331836882944⟩,
   ⟨false, 48533762083⟩, ⟨false, 8174⟩⟩,
  ⟨⟨⟨false, 2317102008282120192⟩, ⟨false, 2317102008282120192⟩⟩, ⟨false, 1586729149364704⟩, ⟨false, 1165076160228011⟩,
   ⟨⟨⟨true, 818980665414243⟩, ⟨true, 818980665414240⟩⟩, ⟨⟨false, 1359036446575739⟩, ⟨false, 1359036446575742⟩⟩⟩, ⟨⟨⟨false, 1116730944749698461⟩, ⟨false, 1116730944749698468⟩⟩, ⟨⟨true, 286600755099078186⟩, ⟨true, 286600755099078178⟩⟩⟩,
   ⟨false, 1559856801065730048⟩, ⟨false, 1567473289352183808⟩, ⟨false, 783736644676091904⟩,
   ⟨false, 60611372271⟩, ⟨false, 10823⟩⟩,
  ⟨⟨⟨false, 2330612807164231680⟩, ⟨false, 2330612807164231680⟩⟩, ⟨false, 1565330929667849⟩, ⟨false, 1161867685440171⟩,
   ⟨⟨⟨true, 863990905252725⟩, ⟨true, 863990905252722⟩⟩, ⟨⟨false, 1305289483223822⟩, ⟨false, 1305289483223824⟩⟩⟩, ⟨⟨⟨false, 1116309921452878870⟩, ⟨false, 1116309921452878877⟩⟩, ⟨⟨true, 288236283369709157⟩, ⟨true, 288236283369709149⟩⟩⟩,
   ⟨false, 1587302337871872000⟩, ⟨false, 1604353437204480000⟩, ⟨false, 802176718602240000⟩,
   ⟨false, 75596757465⟩, ⟨false, 14306⟩⟩,
  ⟨⟨⟨false, 2344123606046343168⟩, ⟨false, 2344123606046343168⟩⟩, ⟨false, 1544041560583730⟩, ⟨false, 1158450099432107⟩,
   ⟨⟨⟨true, 906016879817636⟩, ⟨true, 906016879817633⟩⟩, ⟨⟨false, 1250279070565573⟩, ⟨false, 1250279070565575⟩⟩⟩, ⟨⟨⟨false, 1115886502815259810⟩, ⟨false, 1115886502815259817⟩⟩, ⟨⟨true, 289871193152484583⟩, ⟨true, 289871193152484575⟩⟩⟩,
   ⟨false, 1615067935640911872⟩, ⟨false, 1641880586916200448⟩, ⟨false, 820940293458100224⟩,
   ⟨false, 94166753343⟩, ⟨false, 18881⟩⟩,
  ⟨⟨⟨false, 2357634404928454656⟩, ⟨false, 2357634404928454656⟩⟩, ⟨false, 1522858693660834⟩, ⟨false, 1154821791591083⟩,
   ⟨⟨⟨true, 945034580716963⟩, ⟨true, 945034580716960⟩⟩, ⟨⟨false, 1194155870105447⟩, ⟨false, 1194155870105449⟩⟩⟩, ⟨⟨⟨false, 1115460689745398951⟩, ⟨false, 1115460689745398958⟩⟩, ⟨⟨true, 291505480939269286⟩, ⟨true, 291505480939269278⟩⟩⟩,
   ⟨false, 1643155449798721536⟩, ⟨false, 1680062261659435008⟩, ⟨false, 840031130829717504⟩,
   ⟨false, 117150401021⟩, ⟨false, 24879⟩⟩,
  ⟨⟨⟨false, 2371145203810566144⟩, ⟨false, 2371145203810566144⟩⟩, ⟨false, 1501780030666026⟩, ⟨false, 1150981151304363⟩,
   ⟨⟨⟨true, 981027161645460⟩, ⟨true, 981027161645457⟩⟩, ⟨⟨false, 1137070344622524⟩, ⟨false, 1137070344622526⟩⟩⟩, ⟨⟨⟨false, 1115032483156991851⟩, ⟨false, 1115032483156991858⟩⟩, ⟨⟨true, 293139143223262745⟩, ⟨true, 293139143223262737⟩⟩⟩,
   ⟨false, 1671566735771172864⟩, ⟨false, 1718906028092817408⟩, ⟨false, 859453014046408704⟩,
   ⟨false, 145561988852⟩, ⟨false, 32730⟩⟩
]

def n4NodeChunk11 : List N4NodeConst := [
  ⟨⟨⟨false, 2384656002692677632⟩, ⟨false, 2384656002692677632⟩⟩, ⟨false, 1480803322043331⟩, ⟨false, 1146926567959211⟩,
   ⟨⟨⟨true, 1013984884847470⟩, ⟨true, 1013984884847467⟩⟩, ⟨⟨false, 1079172429167159⟩, ⟨false, 1079172429167161⟩⟩⟩, ⟨⟨⟨false, 1114601883968870004⟩, ⟨false, 1114601883968870011⟩⟩, ⟨⟨true, 294772176499006623⟩, ⟨true, 294772176499006615⟩⟩⟩,
   ⟨false, 1700303648984137728⟩, ⟨false, 1758419496361525248⟩, ⟨false, 879209748180762624⟩,
   ⟨false, 180641012934⟩, ⟨false, 42992⟩⟩,
  ⟨⟨⟨false, 2398166801574789120⟩, ⟨false, 2398166801574789120⟩⟩, ⟨false, 1459926365430863⟩, ⟨false, 1142656430942891⟩,
   ⟨⟨⟨true, 1043905052634772⟩, ⟨true, 1043905052634769⟩⟩, ⟨⟨false, 1020611205877831⟩, ⟨false, 1020611205877833⟩⟩⟩, ⟨⟨⟨false, 1114168893104998865⟩, ⟨false, 1114168893104998872⟩⟩, ⟨⟨true, 296404577262392286⟩, ⟨true, 296404577262392278⟩⟩⟩,
   ⟨false, 1729368044863488000⟩, ⟨false, 1798610320097280000⟩, ⟨false, 899305160048640000⟩,
   ⟨false, 223900452470⟩, ⟨false, 56385⟩⟩,
  ⟨⟨⟨false, 2411677600456900608⟩, ⟨false, 2411677600456900608⟩⟩, ⟨false, 1439147004223096⟩, ⟨false, 1138169129642667⟩,
   ⟨⟨⟨true, 1070791924175606⟩, ⟨true, 1070791924175603⟩⟩, ⟨⟨false, 961534583301001⟩, ⟨false, 961534583301004⟩⟩⟩, ⟨⟨⟨false, 1113733511494475865⟩, ⟨false, 1113733511494475872⟩⟩, ⟨⟨true, 298036342010668327⟩, ⟨true, 298036342010668319⟩⟩⟩,
   ⟨false, 1758761778835095552⟩, ⟨false, 1839486196418347008⟩, ⟨false, 919743098209173504⟩,
   ⟨false, 277185027365⟩, ⟨false, 73838⟩⟩,
  ⟨⟨⟨false, 2425188399339012096⟩, ⟨false, 2425188399339012096⟩⟩, ⟨false, 1418463126180917⟩, ⟨false, 1133463053445803⟩,
   ⟨⟨⟨true, 1094656617802678⟩, ⟨true, 1094656617802674⟩⟩, ⟨⟨false, 902088980885387⟩, ⟨false, 902088980885390⟩⟩⟩, ⟨⟨⟨false, 1113295740071528421⟩, ⟨false, 1113295740071528428⟩⟩, ⟨⟨true, 299667467242448078⟩, ⟨true, 299667467242448070⟩⟩⟩,
   ⟨false, 1788486706324832256⟩, ⟨false, 1881054865929535488⟩, ⟨false, 940527432964767744⟩,
   ⟨false, 342741427418⟩, ⟨false, 96546⟩⟩,
  ⟨⟨⟨false, 2438699198221123584⟩, ⟨false, 2438699198221123584⟩⟩, ⟨false, 1397872662089493⟩, ⟨false, 1128536591739563⟩,
   ⟨⟨⟨true, 1115516999118773⟩, ⟨true, 1115516999118770⟩⟩, ⟨⟨false, 842419019309240⟩, ⟨false, 842419019309243⟩⟩⟩, ⟨⟨⟨false, 1112855579775511933⟩, ⟨false, 1112855579775511940⟩⟩, ⟨⟨true, 301297949457717122⟩, ⟨true, 301297949457717114⟩⟩⟩,
   ⟨false, 1818544682758569984⟩, ⟨false, 1923324112722198528⟩, ⟨false, 961662056361099264⟩,
   ⟨false, 423302884172⟩, ⟨false, 126051⟩⟩,
  ⟨⟨⟨false, 2452209997103235072⟩, ⟨false, 2452209997103235072⟩⟩, ⟨false, 1377373584459486⟩, ⟨false, 1123388133911211⟩,
   ⟨⟨⟨true, 1133397555208958⟩, ⟨true, 1133397555208955⟩⟩, ⟨⟨false, 782667217284936⟩, ⟨false, 782667217284938⟩⟩⟩, ⟨⟨⟨false, 1112413031550907762⟩, ⟨false, 1112413031550907769⟩⟩, ⟨⟨true, 302927785157840810⟩, ⟨true, 302927785157840802⟩⟩⟩,
   ⟨false, 1848937563562180608⟩, ⟨false, 1966301764374233088⟩, ⟨false, 983150882187116544⟩,
   ⟨false, 522190908678⟩, ⟨false, 164331⟩⟩,
  ⟨⟨⟨false, 2465720795985346560⟩, ⟨false, 2465720795985346560⟩⟩, ⟨false, 1356963906268110⟩, ⟨false, 1118016069348011⟩,
   ⟨⟨⟨true, 1148329255297874⟩, ⟨true, 1148329255297871⟩⟩, ⟨⟨false, 722973695469517⟩, ⟨false, 722973695469520⟩⟩⟩, ⟨⟨⟨false, 1111968096347321207⟩, ⟨false, 1111968096347321214⟩⟩, ⟨⟨true, 304556970845571759⟩, ⟨true, 304556970845571751⟩⟩⟩,
   ⟨false, 1879667204161536000⟩, ⟨false, 2009995691950080000⟩, ⟨false, 1004997845975040000⟩,
   ⟨false, 643437553603⟩, ⟨false, 213924⟩⟩,
  ⟨⟨⟨false, 2479231594867458048⟩, ⟨false, 2479231594867458048⟩⟩, ⟨false, 1336641679744001⟩, ⟨false, 1112418787437227⟩,
   ⟨⟨⟨true, 1160349398219413⟩, ⟨true, 1160349398219410⟩⟩, ⟨⟨false, 663475888092796⟩, ⟨false, 663475888092798⟩⟩⟩, ⟨⟨⟨false, 1111520775119479472⟩, ⟨false, 1111520775119479479⟩⟩, ⟨⟨true, 306185503025057363⟩, ⟨true, 306185503025057355⟩⟩⟩,
   ⟨false, 1910735459982508032⟩, ⟨false, 2054413810000723968⟩, ⟨false, 1027206905000361984⟩,
   ⟨false, 791932190796⟩, ⟨false, 278082⟩⟩,
  ⟨⟨⟨false, 2492742393749569536⟩, ⟨false, 2492742393749569536⟩⟩, ⟨false, 1316404995189663⟩, ⟨false, 1106594677566123⟩,
   ⟨⟨⟨true, 1169501447093998⟩, ⟨true, 1169501447093995⟩⟩, ⟨⟨false, 604308262896257⟩, ⟨false, 604308262896260⟩⟩⟩, ⟨⟨⟨false, 1111071068827229606⟩, ⟨false, 1111071068827229613⟩⟩, ⟨⟨true, 307813378201847294⟩, ⟨true, 307813378201847286⟩⟩⟩,
   ⟨false, 1942144186450968576⟩, ⟨false, 2099564076563693568⟩, ⟨false, 1049782038281846784⟩,
   ⟨false, 973597542890⟩, ⟨false, 360966⟩⟩,
  ⟨⟨⟨false, 2506253192631681024⟩, ⟨false, 2506253192631681024⟩⟩, ⟨false, 1296251979839565⟩, ⟨false, 1100542129121963⟩,
   ⟨⟨⟨true, 1175834851635687⟩, ⟨true, 1175834851635684⟩⟩, ⟨⟨false, 545602049956413⟩, ⟨false, 545602049956416⟩⟩⟩, ⟨⟨⟨false, 1110618978435536455⟩, ⟨false, 1110618978435536462⟩⟩, ⟨⟨true, 309440592882900998⟩, ⟨true, 309440592882900990⟩⟩⟩,
   ⟨false, 1973895238992789504⟩, ⟨false, 2145454493163061248⟩, ⟨false, 1072727246581530624⟩,
   ⟨false, 1195600589511⟩, ⟨false, 467895⟩⟩,
  ⟨⟨⟨false, 2519763991513792512⟩, ⟨false, 2519763991513792512⟩⟩, ⟨false, 1276180796758289⟩, ⟨false, 1094259531492011⟩,
   ⟨⟨⟨true, 1179404858537419⟩, ⟨true, 1179404858537417⟩⟩, ⟨⟨false, 487484979945324⟩, ⟨false, 487484979945327⟩⟩⟩, ⟨⟨⟨false, 1110164504914480583⟩, ⟨false, 1110164504914480590⟩⟩, ⟨⟨true, 311067143576595187⟩, ⟨true, 311067143576595179⟩⟩⟩,
   ⟨false, 2005990473033842688⟩, ⟨false, 2192093104809443328⟩, ⟨false, 1096046552404721664⟩,
   ⟨false, 1466605008739⟩, ⟨false, 605654⟩⟩,
  ⟨⟨⟨false, 2533274790395904000⟩, ⟨false, 2533274790395904000⟩⟩, ⟨false, 1256189643768351⟩, ⟨false, 1087745274063531⟩,
   ⟨⟨⟨true, 1180272310407704⟩, ⟨true, 1180272310407702⟩⟩, ⟨⟨false, 430081032358994⟩, ⟨false, 430081032358997⟩⟩⟩, ⟨⟨⟨false, 1109707649239256197⟩, ⟨false, 1109707649239256204⟩⟩, ⟨⟨true, 312693026792731341⟩, ⟨true, 312693026792731333⟩⟩⟩,
   ⟨false, 2038431744000000000⟩, ⟨false, 2239488000000000000⟩, ⟨false, 1119744000000000000⟩,
   ⟨false, 1797073039625⟩, ⟨false, 782892⟩⟩,
  ⟨⟨⟨false, 2546785589278015488⟩, ⟨false, 2546785589278015488⟩⟩, ⟨false, 1236276752415363⟩, ⟨false, 1080997746223787⟩,
   ⟨⟨⟨true, 1178503433756041⟩, ⟨true, 1178503433756038⟩⟩, ⟨⟨false, 373510194221144⟩, ⟨false, 373510194221147⟩⟩⟩, ⟨⟨⟨false, 1109248412390169051⟩, ⟨false, 1109248412390169058⟩⟩, ⟨⟨true, 314318239042543187⟩, ⟨true, 314318239042543179⟩⟩⟩,
   ⟨false, 2071220907317133312⟩, ⟨false, 2287647310718435328⟩, ⟨false, 1143823655359217664⟩,
   ⟨false, 2199626093535⟩, ⟨false, 1010615⟩⟩,
  ⟨⟨⟨false, 2560296388160126976⟩, ⟨false, 2560296388160126976⟩⟩, ⟨false, 1216440386962891⟩, ⟨false, 1074015337360043⟩,
   ⟨⟨⟨true, 1174169616547176⟩, ⟨true, 1174169616547173⟩⟩, ⟨⟨false, 317888229745527⟩, ⟨false, 317888229745530⟩⟩⟩, ⟨⟨⟨false, 1108786795352634342⟩, ⟨false, 1108786795352634349⟩⟩, ⟨⟨true, 315942776838704191⟩, ⟨true, 315942776838704183⟩⟩⟩,
   ⟨false, 2104359818411114496⟩, ⟨false, 2336579212434997248⟩, ⟨false, 1168289606217498624⟩,
   ⟨false, 2689475137873⟩, ⟨false, 1302815⟩⟩,
  ⟨⟨⟨false, 2573807187042238464⟩, ⟨false, 2573807187042238464⟩⟩, ⟨false, 1196678843417839⟩, ⟨false, 1066796436859563⟩,
   ⟨⟨⟨true, 1167347175865944⟩, ⟨true, 1167347175865942⟩⟩, ⟨⟨false, 263326461414716⟩, ⟨false, 263326461414719⟩⟩⟩, ⟨⟨⟨false, 1108322799117174596⟩, ⟨false, 1108322799117174603⟩⟩, ⟨⟨true, 317566636695335038⟩, ⟨true, 317566636695335030⟩⟩⟩,
   ⟨false, 2137850332707815424⟩, ⟨false, 2386291924106477568⟩, ⟨false, 1193145962053238784⟩,
   ⟨false, 3284933867997⟩, ⟨false, 1677257⟩⟩,
  ⟨⟨⟨false, 2587317985924349952⟩, ⟨false, 2587317985924349952⟩⟩, ⟨false, 1176990448588067⟩, ⟨false, 1059339434109611⟩,
   ⟨⟨⟨true, 1158117116254890⟩, ⟨true, 1158117116254887⟩⟩, ⟨⟨false, 209931562906917⟩, ⟨false, 209931562906920⟩⟩⟩, ⟨⟨⟨false, 1107856424679417542⟩, ⟨false, 1107856424679417549⟩⟩, ⟨⟨true, 319189815128011115⟩, ⟨true, 319189815128011107⟩⟩⟩,
   ⟨false, 2171694305633107968⟩, ⟨false, 2436793708176211968⟩, ⟨false, 1218396854088105984⟩,
   ⟨false, 4008030022010⟩, ⟨false, 2156462⟩⟩
]

def n4NodeChunk12 : List N4NodeConst := [
  ⟨⟨⟨false, 2600828784806461440⟩, ⟨false, 2600828784806461440⟩⟩, ⟨false, 1157373559164088⟩, ⟨false, 1051642718497451⟩,
   ⟨⟨⟨true, 1146564879305985⟩, ⟨true, 1146564879305983⟩⟩, ⟨⟨false, 157805364275204⟩, ⟨false, 157805364275208⟩⟩⟩, ⟨⟨⟨false, 1107387673040093980⟩, ⟨false, 1107387673040093987⟩⟩, ⟨⟨true, 320812308653769984⟩, ⟨true, 320812308653769976⟩⟩⟩,
   ⟨false, 2205893592612864000⟩, ⟨false, 2488092870574080000⟩, ⟨false, 1244046435287040000⟩,
   ⟨false, 4885232936288⟩, ⟨false, 2768954⟩⟩,
  ⟨⟨⟨false, 2614339583688572928⟩, ⟨false, 2614339583688572928⟩⟩, ⟨false, 1137826560832100⟩, ⟨false, 1043704679410347⟩,
   ⟨⟨⟨true, 1132780085105640⟩, ⟨true, 1132780085105638⟩⟩, ⟨⟨false, 107044669755471⟩, ⟨false, 107044669755474⟩⟩⟩, ⟨⟨⟨false, 1106916545205035629⟩, ⟨false, 1106916545205035636⟩⟩, ⟨⟨true, 322434113791118859⟩, ⟨true, 322434113791118851⟩⟩⟩,
   ⟨false, 2240450049072955392⟩, ⟨false, 2540197760716505088⟩, ⟨false, 1270098880358252544⟩,
   ⟨false, 5948318654465⟩, ⟨false, 3550806⟩⟩,
  ⟨⟨⟨false, 2627850382570684416⟩, ⟨false, 2627850382570684416⟩⟩, ⟨false, 1118347867411024⟩, ⟨false, 1035523706235563⟩,
   ⟨⟨⟨true, 1116856266148691⟩, ⟨true, 1116856266148689⟩⟩, ⟨⟨false, 57741088550537⟩, ⟨false, 57741088550540⟩⟩⟩, ⟨⟨⟨false, 1106443042185172966⟩, ⟨false, 1106443042185172973⟩⟩, ⟨⟨true, 324055227060042073⟩, ⟨true, 324055227060042065⟩⟩⟩,
   ⟨false, 2275365530439254016⟩, ⟨false, 2593116771506454528⟩, ⟨false, 1296558385753227264⟩,
   ⟨false, 7235397666995⟩, ⟨false, 4547592⟩⟩,
  ⟨⟨⟨false, 2641361181452795904⟩, ⟨false, 2641361181452795904⟩⟩, ⟨false, 1098935920015507⟩, ⟨false, 1027098188360363⟩,
   ⟨⟨⟨true, 1098890594352157⟩, ⟨true, 1098890594352155⟩⟩, ⟨⟨false, 9980878908280⟩, ⟨false, 9980878908283⟩⟩⟩, ⟨⟨⟨false, 1105967164996533066⟩, ⟨false, 1105967164996533073⟩⟩, ⟨⟨true, 325675644982008552⟩, ⟨true, 325675644982008544⟩⟩⟩,
   ⟨false, 2310641892137631744⟩, ⟨false, 2646858339333439488⟩, ⟨false, 1323429169666719744⟩,
   ⟨false, 8792134762645⟩, ⟨false, 5816811⟩⟩,
  ⟨⟨⟨false, 2654871980334907392⟩, ⟨false, 2654871980334907392⟩⟩, ⟨false, 1079589186242186⟩, ⟨false, 1018426515172011⟩,
   ⟨⟨⟨true, 1078983601813273⟩, ⟨true, 1078983601813270⟩⟩, ⟨⟨true, 36155194218649⟩, ⟨true, 36155194218646⟩⟩⟩, ⟨⟨⟨false, 1105488914660237416⟩, ⟨false, 1105488914660237423⟩⟩, ⟨⟨true, 327295364079979266⟩, ⟨true, 327295364079979258⟩⟩⟩,
   ⟨false, 2346280989593960448⟩, ⟨false, 2701430944073515008⟩, ⟨false, 1350715472036757504⟩,
   ⟨false, 10673195621995⟩, ⟨false, 7430928⟩⟩,
  ⟨⟨⟨false, 2668382779217018880⟩, ⟨false, 2668382779217018880⟩⟩, ⟨false, 1060306159383595⟩, ⟨false, 1009507076057771⟩,
   ⟨⟨⟨true, 1057238895968565⟩, ⟨true, 1057238895968562⟩⟩, ⟨⟨true, 80591987674751⟩, ⟨true, 80591987674747⟩⟩⟩, ⟨⟨⟨false, 1105008292202499722⟩, ⟨false, 1105008292202499729⟩⟩, ⟨⟨true, 328914380878414709⟩, ⟨true, 328914380878414701⟩⟩⟩,
   ⟨false, 2382284678234112000⟩, ⟨false, 2756843109089280000⟩, ⟨false, 1378421554544640000⟩,
   ⟨false, 12943960797056⟩, ⟨false, 9481154⟩⟩,
  ⟨⟨⟨false, 2681893578099130368⟩, ⟨false, 2681893578099130368⟩⟩, ⟨false, 1041085357656896⟩, ⟨false, 1000338260404907⟩,
   ⟨⟨⟨true, 1033762869821502⟩, ⟨true, 1033762869821500⟩⟩, ⟨⟨true, 123260094539906⟩, ⟨true, 123260094539902⟩⟩⟩, ⟨⟨⟨false, 1104525298654623710⟩, ⟨false, 1104525298654623717⟩⟩, ⟨⟨true, 330532691903282339⟩, ⟨true, 330532691903282331⟩⟩⟩,
   ⟨false, 2418654813483958272⟩, ⟨false, 2813103401229877248⟩, ⟨false, 1406551700614938624⟩,
   ⟨false, 15682554740423⟩, ⟨false, 12082169⟩⟩,
  ⟨⟨⟨false, 2695404376981241856⟩, ⟨false, 2695404376981241856⟩⟩, ⟨false, 1021925323462979⟩, ⟨false, 990918457600683⟩,
   ⟨⟨⟨true, 1008664407915577⟩, ⟨true, 1008664407915575⟩⟩, ⟨⟨true, 164095944310387⟩, ⟨true, 164095944310384⟩⟩⟩, ⟨⟨⟨false, 1104039935053000914⟩, ⟨false, 1104039935053000921⟩⟩, ⟨⟨true, 332150293682064037⟩, ⟨true, 332150293682064029⟩⟩⟩,
   ⟨false, 2455393250769371136⟩, ⟨false, 2870220430830993408⟩, ⟨false, 1435110215415496704⟩,
   ⟨false, 18982245733410⟩, ⟨false, 15377990⟩⟩,
  ⟨⟨⟨false, 2708915175863353344⟩, ⟨false, 2708915175863353344⟩⟩, ⟨false, 1002824622659319⟩, ⟨false, 981246057032363⟩,
   ⟨⟨⟨true, 982054588737440⟩, ⟨true, 982054588737438⟩⟩, ⟨⟨true, 203041888661331⟩, ⟨true, 203041888661328⟩⟩⟩, ⟨⟨⟨false, 1103552202439108450⟩, ⟨false, 1103552202439108457⟩⟩, ⟨⟨true, 333767182743763573⟩, ⟨true, 333767182743763565⟩⟩⟩,
   ⟨false, 2492501845516222464⟩, ⟨false, 2928202851714859008⟩, ⟨false, 1464101425857429504⟩,
   ⟨false, 22954282101859⟩, ⟨false, 19549267⟩⟩,
  ⟨⟨⟨false, 2722425974745464832⟩, ⟨false, 2722425974745464832⟩⟩, ⟨false, 983781843857059⟩, ⟨false, 971319448087211⟩,
   ⟨⟨⟨true, 954046384240963⟩, ⟨true, 954046384240961⟩⟩, ⟨⟨true, 240046272661939⟩, ⟨true, 240046272661936⟩⟩⟩, ⟨⟨⟨false, 1103062101859506783⟩, ⟨false, 1103062101859506790⟩⟩, ⟨⟨true, 335383355618914025⟩, ⟨true, 335383355618914017⟩⟩⟩,
   ⟨false, 2529982453150384128⟩, ⟨false, 2987059361190248448⟩, ⟨false, 1493529680595124224⟩,
   ⟨false, 27731241215856⟩, ⟨false, 24822345⟩⟩,
  ⟨⟨⟨false, 2735936773627576320⟩, ⟨false, 2735936773627576320⟩⟩, ⟨false, 964795597735896⟩, ⟨false, 961137020152491⟩,
   ⟨⟨⟨true, 924754357187833⟩, ⟨true, 924754357187831⟩⟩, ⟨⟨true, 275063491347432⟩, ⟨true, 275063491347429⟩⟩⟩, ⟨⟨⟨false, 1102569634365837478⟩, ⟨false, 1102569634365837485⟩⟩, ⟨⟨true, 336998808839585254⟩, ⟨true, 336998808839585246⟩⟩⟩,
   ⟨false, 2567836929097728000⟩, ⟨false, 3046798700052480000⟩, ⟨false, 1523399350026240000⟩,
   ⟨false, 33470980693285⟩, ⟨false, 31480506⟩⟩,
  ⟨⟨⟨false, 2749447572509687808⟩, ⟨false, 2749447572509687808⟩⟩, ⟨false, 945864516378897⟩, ⟨false, 950697162615467⟩,
   ⟨⟨⟨true, 894294357003431⟩, ⟨true, 894294357003429⟩⟩, ⟨⟨true, 308054031584714⟩, ⟨true, 308054031584711⟩⟩⟩, ⟨⟨⟨false, 1102074801014820946⟩, ⟨false, 1102074801014820953⟩⟩, ⟨⟨true, 338613538939391325⟩, ⟨true, 338613538939391317⟩⟩⟩,
   ⟨false, 2606067128784125952⟩, ⟨false, 3107429652583415808⟩, ⟨false, 1553714826291707904⟩,
   ⟨false, 40361296252624⟩, ⟨false, 39877895⟩⟩,
  ⟨⟨⟨false, 2762958371391799296⟩, ⟨false, 2762958371391799296⟩⟩, ⟨false, 926987252622159⟩, ⟨false, 939998264863403⟩,
   ⟨⟨⟨true, 862783214848371⟩, ⟨true, 862783214848369⟩⟩, ⟨⟨true, 338984499201804⟩, ⟨true, 338984499201801⟩⟩⟩, ⟨⟨⟨false, 1101577602868254178⟩, ⟨false, 1101577602868254185⟩⟩, ⟨⟨true, 340227542453497951⟩, ⟨true, 340227542453497943⟩⟩⟩,
   ⟨false, 2644674907635449856⟩, ⟨false, 3168961046551461888⟩, ⟨false, 1584480523275730944⟩,
   ⟨false, 48625408116159⟩, ⟨false, 50456761⟩⟩,
  ⟨⟨⟨false, 2776469170273910784⟩, ⟨false, 2776469170273910784⟩⟩, ⟨false, 908162479425987⟩, ⟨false, 929038716283563⟩,
   ⟨⟨⟨true, 830338438606103⟩, ⟨true, 830338438606100⟩⟩, ⟨⟨true, 367827631384133⟩, ⟨true, 367827631384130⟩⟩⟩, ⟨⟨⟨false, 1101078040993008466⟩, ⟨false, 1101078040993008473⟩⟩, ⟨⟨true, 341840815918629936⟩, ⟨true, 341840815918629928⟩⟩⟩,
   ⟨false, 2683662121077571584⟩, ⟨false, 3231401753211568128⟩, ⟨false, 1615700876605784064⟩,
   ⟨false, 58528418129023⟩, ⟨false, 63768769⟩⟩,
  ⟨⟨⟨false, 2789979969156022272⟩, ⟨false, 2789979969156022272⟩⟩, ⟨false, 889388889259072⟩, ⟨false, 917816906263211⟩,
   ⟨⟨⟨true, 797077908485518⟩, ⟨true, 797077908485516⟩⟩, ⟨⟨true, 394562294373828⟩, ⟨true, 394562294373824⟩⟩⟩, ⟨⟨⟨false, 1100576116461027106⟩, ⟨false, 1100576116461027113⟩⟩, ⟨⟨true, 343453355873078590⟩, ⟨true, 343453355873078582⟩⟩⟩,
   ⟨false, 2723030624536363008⟩, ⟨false, 3294760687305228288⟩, ⟨false, 1647380343652614144⟩,
   ⟨false, 70384903266485⟩, ⟨false, 80501331⟩⟩,
  ⟨⟨⟨false, 2803490768038133760⟩, ⟨false, 2803490768038133760⟩⟩, ⟨false, 870665193501477⟩, ⟨false, 906331224189611⟩,
   ⟨⟨⟨true, 763119573934384⟩, ⟨true, 763119573934382⟩⟩, ⟨⟨true, 419173466541043⟩, ⟨true, 419173466541040⟩⟩⟩, ⟨⟨⟨false, 1100071830349323113⟩, ⟨false, 1100071830349323120⟩⟩, ⟨⟨true, 345065158856709170⟩, ⟨true, 345065158856709162⟩⟩⟩,
   ⟨false, 2762782273437696000⟩, ⟨false, 3359046807060480000⟩, ⟨false, 1679523403530240000⟩,
   ⟨false, 84567838450874⟩, ⟨false, 101510093⟩⟩
]

def n4NodeChunk13 : List N4NodeConst := [
  ⟨⟨⟨false, 2817001566920245248⟩, ⟨false, 2817001566920245248⟩⟩, ⟨false, 851990121858287⟩, ⟨false, 894580059450027⟩,
   ⟨⟨⟨true, 728581152554870⟩, ⟨true, 728581152554868⟩⟩, ⟨⟨true, 441652206929079⟩, ⟨true, 441652206929076⟩⟩⟩, ⟨⟨⟨false, 1099565183739976896⟩, ⟨false, 1099565183739976903⟩⟩, ⟨⟨true, 346676221410968302⟩, ⟨true, 346676221410968294⟩⟩⟩,
   ⟨false, 2802918923207442432⟩, ⟨false, 3424269114191904768⟩, ⟨false, 1712134557095952384⟩,
   ⟨false, 101519073163139⟩, ⟨false, 127858976⟩⟩,
  ⟨⟨⟨false, 2830512365802356736⟩, ⟨false, 2830512365802356736⟩⟩, ⟨false, 833362421796330⟩, ⟨false, 882561801431723⟩,
   ⟨⟨⟨true, 693579831706290⟩, ⟨true, 693579831706288⟩⟩, ⟨⟨true, 461995609407458⟩, ⟨true, 461995609407455⟩⟩⟩, ⟨⟨⟨false, 1099056177720133943⟩, ⟨false, 1099056177720133950⟩⟩, ⟨⟨true, 348286540078891395⟩, ⟨true, 348286540078891387⟩⟩⟩,
   ⟨false, 2843442429271474176⟩, ⟨false, 3490436653900627968⟩, ⟨false, 1745218326950313984⟩,
   ⟨false, 121761622869390⟩, ⟨false, 160869490⟩⟩,
  ⟨⟨⟨false, 2844023164684468224⟩, ⟨false, 2844023164684468224⟩⟩, ⟨false, 814780857985362⟩, ⟨false, 870274839521963⟩,
   ⟨⟨⟨true, 658231973472488⟩, ⟨true, 658231973472486⟩⟩, ⟨⟨true, 480206742599295⟩, ⟨true, 480206742599292⟩⟩⟩, ⟨⟨⟨false, 1098544813382002487⟩, ⟨false, 1098544813382002494⟩⟩, ⟨⟨true, 349896111405110072⟩, ⟨true, 349896111405110064⟩⟩⟩,
   ⟨false, 2884354647055663104⟩, ⟨false, 3557558514874318848⟩, ⟨false, 1778779257437159424⟩,
   ⟨false, 145914078542930⟩, ⟨false, 202181392⟩⟩,
  ⟨⟨⟨false, 2857533963566579712⟩, ⟨false, 2857533963566579712⟩⟩, ⟨false, 796244211762004⟩, ⟨false, 857717563108011⟩,
   ⟨⟨⟨true, 622652823662209⟩, ⟨true, 622652823662207⟩⟩, ⟨⟨true, 496294575780911⟩, ⟨true, 496294575780908⟩⟩⟩, ⟨⟨⟨false, 1098031091822851162⟩, ⟨false, 1098031091822851169⟩⟩, ⟨⟨true, 351504931935859572⟩, ⟨true, 351504931935859564⟩⟩⟩,
   ⟨false, 2925657431985881088⟩, ⟨false, 3625643829287190528⟩, ⟨false, 1812821914643595264⟩,
   ⟨false, 174707486410016⟩, ⟨false, 253827233⟩⟩,
  ⟨⟨⟨false, 2871044762448691200⟩, ⟨false, 2871044762448691200⟩⟩, ⟨false, 777751280598926⟩, ⟨false, 844888361577131⟩,
   ⟨⟨⟨true, 586956225500077⟩, ⟨true, 586956225500074⟩⟩, ⟨⟨true, 510273890982913⟩, ⟨true, 510273890982910⟩⟩⟩, ⟨⟨⟨false, 1097515014145006646⟩, ⟨false, 1097515014145006653⟩⟩, ⟨⟨true, 353112998218986168⟩, ⟨true, 353112998218986160⟩⟩⟩,
   ⟨false, 2967352639488000000⟩, ⟨false, 3694701772800000000⟩, ⟨false, 1847350886400000000⟩,
   ⟨false, 209005106470414⟩, ⟨false, 318323883⟩⟩,
  ⟨⟨⟨false, 2884555561330802688⟩, ⟨false, 2884555561330802688⟩⟩, ⟨false, 759300877591610⟩, ⟨false, 831785624316587⟩,
   ⟨⟨⟨true, 551254338653794⟩, ⟨true, 551254338653791⟩⟩, ⟨⟨true, 522165181552610⟩, ⟨true, 522165181552608⟩⟩⟩, ⟨⟨⟨false, 1096996581455851304⟩, ⟨false, 1096996581455851311⟩⟩, ⟨⟨true, 354720306803954572⟩, ⟨true, 354720306803954564⟩⟩⟩,
   ⟨false, 3009442124987891712⟩, ⟨false, 3764741564560048128⟩, ⟨false, 1882370782280024064⟩,
   ⟨false, 249825523471654⟩, ⟨false, 398784787⟩⟩,
  ⟨⟨⟨false, 2898066360212914176⟩, ⟨false, 2898066360212914176⟩⟩, ⟨false, 740891830957998⟩, ⟨false, 818407740713643⟩,
   ⟨⟨⟨true, 515657364229589⟩, ⟨true, 515657364229586⟩⟩, ⟨⟨true, 531994537467671⟩, ⟨true, 531994537467667⟩⟩⟩, ⟨⟨⟨false, 1096475794867820803⟩, ⟨false, 1096475794867820810⟩⟩, ⟨⟨true, 356326854241855340⟩, ⟨true, 356326854241855332⟩⟩⟩,
   ⟨false, 3051927743911428096⟩, ⟨false, 3835772467201179648⟩, ⟨false, 1917886233600589824⟩,
   ⟨false, 298369659140355⟩, ⟨false, 499057522⟩⟩,
  ⟨⟨⟨false, 2911577159095025664⟩, ⟨false, 2911577159095025664⟩⟩, ⟨false, 722522983546056⟩, ⟨false, 804753100155563⟩,
   ⟨⟨⟨true, 480273276353079⟩, ⟨true, 480273276353076⟩⟩, ⟨⟨true, 539793517720311⟩, ⟨true, 539793517720308⟩⟩⟩, ⟨⟨⟨false, 1095952655498401728⟩, ⟨false, 1095952655498401735⟩⟩, ⟨⟨true, 357932637085412271⟩, ⟨true, 357932637085412263⟩⟩⟩,
   ⟨false, 3094811351684481024⟩, ⟨false, 3907803786843783168⟩, ⟨false, 1953901893421891584⟩,
   ⟨false, 356052321071015⟩, ⟨false, 623892189⟩⟩,
  ⟨⟨⟨false, 2925087957977137152⟩, ⟨false, 2925087957977137152⟩⟩, ⟨false, 704193192355472⟩, ⟨false, 790820092029611⟩,
   ⟨⟨⟨true, 445207560936396⟩, ⟨true, 445207560936393⟩⟩, ⟨⟨true, 545599010119926⟩, ⟨true, 545599010119922⟩⟩⟩, ⟨⟨⟨false, 1095427164470129184⟩, ⟨false, 1095427164470129191⟩⟩, ⟨⟨true, 359537651888989807⟩, ⟨true, 359537651888989799⟩⟩⟩,
   ⟨false, 3138094803732922368⟩, ⟨false, 3980844873094791168⟩, ⟨false, 1990422436547395584⟩,
   ⟨false, 424539023427348⟩, ⟨false, 779147364⟩⟩,
  ⟨⟨⟨false, 2938598756859248640⟩, ⟨false, 2938598756859248640⟩⟩, ⟨false, 685901328067506⟩, ⟨false, 776607105723051⟩,
   ⟨⟨⟨true, 410562962214866⟩, ⟨true, 410562962214863⟩⟩, ⟨⟨true, 549453078889856⟩, ⟨true, 549453078889854⟩⟩⟩, ⟨⟨⟨false, 1094899322910584387⟩, ⟨false, 1094899322910584394⟩⟩, ⟨⟨true, 361141895208600423⟩, ⟨true, 361141895208600415⟩⟩⟩,
   ⟨false, 3181779955482624000⟩, ⟨false, 4054905119047680000⟩, ⟨false, 2027452559523840000⟩,
   ⟨false, 505788929446626⟩, ⟨false, 972041740⟩⟩,
  ⟨⟨⟨false, 2952109555741360128⟩, ⟨false, 2952109555741360128⟩⟩, ⟨false, 667646274591151⟩, ⟨false, 762112530623147⟩,
   ⟨⟨⟨true, 376439237617595⟩, ⟨true, 376439237617593⟩⟩, ⟨⟨true, 551402800460959⟩, ⟨true, 551402800460956⟩⟩⟩, ⟨⟨⟨false, 1094369131952392246⟩, ⟨false, 1094369131952392253⟩⟩, ⟨⟨true, 362745363601912019⟩, ⟨true, 362745363601912011⟩⟩⟩,
   ⟨false, 3225868662359457792⟩, ⟨false, 4129993961282469888⟩, ⟨false, 2064996980641234944⟩,
   ⟨false, 602104897846511⟩, ⟨false, 1211461328⟩⟩,
  ⟨⟨⟨false, 2965620354623471616⟩, ⟨false, 2965620354623471616⟩⟩, ⟨false, 649426928609814⟩, ⟨false, 747334756117163⟩,
   ⟨⟨⟨true, 342932921516243⟩, ⟨true, 342932921516240⟩⟩, ⟨⟨true, 551500087890615⟩, ⟨true, 551500087890613⟩⟩⟩, ⟨⟨⟨false, 1093836592733218933⟩, ⟨false, 1093836592733218940⟩⟩, ⟨⟨true, 364348053628255307⟩, ⟨true, 364348053628255299⟩⟩⟩,
   ⟨false, 3270362779789295616⟩, ⟨false, 4206120879865724928⟩, ⟨false, 2103060439932862464⟩,
   ⟨false, 716191767115942⟩, ⟨false, 1508334109⟩⟩,
  ⟨⟨⟨false, 2979131153505583104⟩, ⟨false, 2979131153505583104⟩⟩, ⟨false, 631242199149157⟩, ⟨false, 732272171592363⟩,
   ⟨⟨⟨true, 310137098374884⟩, ⟨true, 310137098374881⟩⟩, ⟨⟨true, 549801504360869⟩, ⟨true, 549801504360866⟩⟩⟩, ⟨⟨⟨false, 1093301706395769439⟩, ⟨false, 1093301706395769446⟩⟩, ⟨⟨true, 365949961848631195⟩, ⟨true, 365949961848631187⟩⟩⟩,
   ⟨false, 3315264163198009344⟩, ⟨false, 4283295398350553088⟩, ⟨false, 2141647699175276544⟩,
   ⟨false, 851224186173620⟩, ⟨false, 1876086571⟩⟩,
  ⟨⟨⟨false, 2992641952387694592⟩, ⟨false, 2992641952387694592⟩⟩, ⟨false, 613091007142683⟩, ⟨false, 716923166436011⟩,
   ⟨⟨⟨true, 278141185801441⟩, ⟨true, 278141185801437⟩⟩, ⟨⟨true, 546368066233325⟩, ⟨true, 546368066233322⟩⟩⟩, ⟨⟨⟨false, 1092764474087785123⟩, ⟨false, 1092764474087785130⟩⟩, ⟨⟨true, 367551084825718158⟩, ⟨true, 367551084825718150⟩⟩⟩,
   ⟨false, 3360574668011470848⟩, ⟨false, 4361527083776606208⟩, ⟨false, 2180763541888303104⟩,
   ⟨false, 1010925500240183⟩, ⟨false, 2331199488⟩⟩,
  ⟨⟨⟨false, 3006152751269806080⟩, ⟨false, 3006152751269806080⟩⟩, ⟨false, 594972285015302⟩, ⟨false, 701286130035371⟩,
   ⟨⟨⟨true, 247030727977534⟩, ⟨true, 247030727977531⟩⟩, ⟨⟨true, 541265036161335⟩, ⟨true, 541265036161332⟩⟩⟩, ⟨⟨⟨false, 1092224896962041251⟩, ⟨false, 1092224896962041258⟩⟩, ⟨⟨true, 369151419123879623⟩, ⟨true, 369151419123879615⟩⟩⟩,
   ⟨false, 3406296149655552000⟩, ⟨false, 4440825546670080000⟩, ⟨false, 2220412773335040000⟩,
   ⟨false, 1199659430680043⟩, ⟨false, 2893883926⟩⟩,
  ⟨⟨⟨false, 3019663550151917568⟩, ⟨false, 3019663550151917568⟩⟩, ⟨false, 576884976270112⟩, ⟨false, 685359451777707⟩,
   ⟨⟨⟨true, 216887199919040⟩, ⟨true, 216887199919037⟩⟩, ⟨⟨true, 534561706781740⟩, ⟨true, 534561706781737⟩⟩⟩, ⟨⟨⟨false, 1091682976176344521⟩, ⟨false, 1091682976176344528⟩⟩, ⟨⟨true, 370750961309171343⟩, ⟨true, 370750961309171335⟩⟩⟩,
   ⟨false, 3452430463556124672⟩, ⟨false, 4521200441043714048⟩, ⟨false, 2260600220521857024⟩,
   ⟨false, 1422536551217912⟩, ⟨false, 3588902754⟩⟩
]

def n4NodeChunk14 : List N4NodeConst := [
  ⟨⟨⟨false, 3033174349034029056⟩, ⟨false, 3033174349034029056⟩⟩, ⟨false, 558828035086611⟩, ⟨false, 669141521050283⟩,
   ⟨⟨⟨true, 187787822993981⟩, ⟨true, 187787822993978⟩⟩, ⟨⟨true, 526331175528950⟩, ⟨true, 526331175528948⟩⟩⟩, ⟨⟨⟨false, 1091138712893530579⟩, ⟨false, 1091138712893530586⟩⟩, ⟨⟨true, 372349707949348756⟩, ⟨true, 372349707949348748⟩⟩⟩,
   ⟨false, 3498979465139060736⟩, ⟨false, 4602661464396791808⟩, ⟨false, 2301330732198395904⟩,
   ⟨false, 1685537865086464⟩, ⟨false, 4446568105⟩⟩,
  ⟨⟨⟨false, 3046685147916140544⟩, ⟨false, 3046685147916140544⟩⟩, ⟨false, 540800425922515⟩, ⟨false, 652630727240363⟩,
   ⟨⟨⟨true, 159805392097900⟩, ⟨true, 159805392097897⟩⟩, ⟨⟨true, 516650111133456⟩, ⟨true, 516650111133454⟩⟩⟩, ⟨⟨⟨false, 1090592108281461522⟩, ⟨false, 1090592108281461529⟩⟩, ⟨⟨true, 373947655613874352⟩, ⟨true, 373947655613874344⟩⟩⟩,
   ⟨false, 3545945009830232064⟩, ⟨false, 4685218357715140608⟩, ⟨false, 2342609178857570304⟩,
   ⟨false, 1995658133724777⟩, ⟨false, 5503951401⟩⟩,
  ⟨⟨⟨false, 3060195946798252032⟩, ⟨false, 3060195946798252032⟩⟩, ⟨false, 522801123129018⟩, ⟨false, 635825459735211⟩,
   ⟨⟨⟨true, 133008114859366⟩, ⟨true, 133008114859364⟩⟩, ⟨⟨true, 505598512384905⟩, ⟨true, 505598512384903⟩⟩⟩, ⟨⟨⟨false, 1090043163513023395⟩, ⟨false, 1090043163513023402⟩⟩, ⟨⟨true, 375544800873925041⟩, ⟨true, 375544800873925033⟩⟩⟩,
   ⟨false, 3593328953055510528⟩, ⟨false, 4768880905471131648⟩, ⟨false, 2384440452735565824⟩,
   ⟨false, 2361072003761930⟩, ⟨false, 6806349986⟩⟩,
  ⟨⟨⟨false, 3073706745680363520⟩, ⟨false, 3073706745680363520⟩⟩, ⟨false, 504829110566929⟩, ⟨false, 618724107922091⟩,
   ⟨⟨⟨true, 107459463220138⟩, ⟨true, 107459463220135⟩⟩, ⟨⟨true, 493259459756524⟩, ⟨true, 493259459756521⟩⟩⟩, ⟨⟨⟨false, 1089491879766123672⟩, ⟨false, 1089491879766123679⟩⟩, ⟨⟨true, 377141140302399504⟩, ⟨true, 377141140302399496⟩⟩⟩,
   ⟨false, 3641133150240768000⟩, ⟨false, 4853658935623680000⟩, ⟨false, 2426829467811840000⟩,
   ⟨false, 2791326432151001⟩, ⟨false, 8409063265⟩⟩,
  ⟨⟨⟨false, 3087217544562475008⟩, ⟨false, 3087217544562475008⟩⟩, ⟨false, 486883381234568⟩, ⟨false, 601325061188267⟩,
   ⟨⟨⟨true, 83218037705440⟩, ⟨true, 83218037705437⟩⟩, ⟨⟨true, 479718860503064⟩, ⟨true, 479718860503061⟩⟩⟩, ⟨⟨⟨false, 1088938258223688731⟩, ⟨false, 1088938258223688738⟩⟩, ⟨⟨true, 378736670473925548⟩, ⟨true, 378736670473925540⟩⟩⟩,
   ⟨false, 3689359456811876352⟩, ⟨false, 4939562319618244608⟩, ⟨false, 2469781159809122304⟩,
   ⟨false, 3297563427361671⟩, ⟨false, 10379541835⟩⟩,
  ⟨⟨⟨false, 3100728343444586496⟩, ⟨false, 3100728343444586496⟩⟩, ⟨false, 468962936901934⟩, ⟨false, 583626708921003⟩,
   ⟨⟨⟨true, 60337444670215⟩, ⟨true, 60337444670212⟩⟩, ⟨⟨true, 465065187858357⟩, ⟨true, 465065187858355⟩⟩⟩, ⟨⟨⟨false, 1088382300073661313⟩, ⟨false, 1088382300073661320⟩⟩, ⟨⟨true, 380331387964867459⟩, ⟨true, 380331387964867451⟩⟩⟩,
   ⟨false, 3738009728194707456⟩, ⟨false, 5026600972386828288⟩, ⟨false, 2513300486193414144⟩,
   ⟨false, 3892777716441566⟩, ⟨false, 12799985749⟩⟩,
  ⟨⟨⟨false, 3114239142326697984⟩, ⟨false, 3114239142326697984⟩⟩, ⟨false, 451066787746373⟩, ⟨false, 565627440507563⟩,
   ⟨⟨⟨true, 38866186776931⟩, ⟨true, 38866186776928⟩⟩, ⟨⟨true, 449389214971121⟩, ⟨true, 449389214971118⟩⟩⟩, ⟨⟨⟨false, 1087824006508997974⟩, ⟨false, 1087824006508997981⟩⟩, ⟨⟨true, 381925289353333344⟩, ⟨true, 381925289353333336⟩⟩⟩,
   ⟨false, 3787085819815133184⟩, ⟨false, 5114784852347977728⟩, ⟨false, 2557392426173988864⟩,
   ⟨false, 4592114623649123⟩, ⟨false, 15770483161⟩⟩,
  ⟨⟨⟨false, 3127749941208809472⟩, ⟨false, 3127749941208809472⟩⟩, ⟨false, 433193951999310⟩, ⟨false, 547325645335211⟩,
   ⟨⟨⟨true, 18847566929646⟩, ⟨true, 18847566929642⟩⟩, ⟨⟨true, 432783744228707⟩, ⟨true, 432783744228705⟩⟩⟩, ⟨⟨⟨false, 1087263378727666526⟩, ⟨false, 1087263378727666533⟩⟩, ⟨⟨true, 383518371219182475⟩, ⟨true, 383518371219182467⟩⟩⟩,
   ⟨false, 3836589587099025408⟩, ⟨false, 5204123961406783488⟩, ⟨false, 2602061980703391744⟩,
   ⟨false, 5413214217711771⟩, ⟨false, 19412798611⟩⟩,
  ⟨⟨⟨false, 3141260740090920960⟩, ⟨false, 3141260740090920960⟩⟩, ⟨false, 415343455597426⟩, ⟨false, 528719712791211⟩,
   ⟨⟨⟨true, 319605857826⟩, ⟨true, 319605857823⟩⟩, ⟨⟨true, 415343332628135⟩, ⟨true, 415343332628133⟩⟩⟩, ⟨⟨⟨false, 1086700417932643464⟩, ⟨false, 1086700417932643471⟩⟩, ⟨⟨true, 385110630144032631⟩, ⟨true, 385110630144032623⟩⟩⟩,
   ⟨false, 3886522885472256000⟩, ⟨false, 5294628344954880000⟩, ⟨false, 2647314172477440000⟩,
   ⟨false, 6376608664544967⟩, ⟨false, 23874941660⟩⟩,
  ⟨⟨⟨false, 3154771538973032448⟩, ⟨false, 3154771538973032448⟩⟩, ⟨false, 397514331837883⟩, ⟨false, 509808032262827⟩,
   ⟨⟨⟨false, 16685026488420⟩, ⟨false, 16685026488423⟩⟩, ⟨⟨true, 397164013861835⟩, ⟨true, 397164013861833⟩⟩⟩, ⟨⟨⟨false, 1086135125331911389⟩, ⟨false, 1086135125331911396⟩⟩, ⟨⟨true, 386702062711267429⟩, ⟨true, 386702062711267421⟩⟩⟩,
   ⟨false, 3936887570360696832⟩, ⟨false, 5386308091870445568⟩, ⟨false, 2693154045935222784⟩,
   ⟨false, 7506180725146606⟩, ⟨false, 29336672153⟩⟩,
  ⟨⟨⟨false, 3168282337855143936⟩, ⟨false, 3168282337855143936⟩⟩, ⟨false, 379705621041581⟩, ⟨false, 490588993137323⟩,
   ⟨⟨⟨false, 32139065601965⟩, ⟨false, 32139065601968⟩⟩, ⟨⟨true, 378343017792127⟩, ⟨true, 378343017792125⟩⟩⟩, ⟨⟨⟨false, 1085567502138456411⟩, ⟨false, 1085567502138456418⟩⟩, ⟨⟨true, 388292665506043655⟩, ⟨true, 388292665506043647⟩⟩⟩,
   ⟨false, 3987685497190219776⟩, ⟨false, 5479173334518202368⟩, ⟨false, 2739586667259101184⟩,
   ⟨false, 8829692480930897⟩, ⟨false, 36016128789⟩⟩,
  ⟨⟨⟨false, 3181793136737255424⟩, ⟨false, 3181793136737255424⟩⟩, ⟨false, 361916370217155⟩, ⟨false, 471060984801963⟩,
   ⟨⟨⟨false, 46020693043851⟩, ⟨false, 46020693043854⟩⟩, ⟨⟨true, 358978487993577⟩, ⟨true, 358978487993575⟩⟩⟩, ⟨⟨⟨false, 1084997549570265548⟩, ⟨false, 1084997549570265555⟩⟩, ⟨⟨true, 389882435115298600⟩, ⟨true, 389882435115298592⟩⟩⟩,
   ⟨false, 4038918521386696704⟩, ⟨false, 5573234248749416448⟩, ⟨false, 2786617124374708224⟩,
   ⟨false, 10379394669703825⟩, ⟨false, 44177803841⟩⟩,
  ⟨⟨⟨false, 3195303935619366912⟩, ⟨false, 3195303935619366912⟩⟩, ⟨false, 344145632733779⟩, ⟨false, 451222396644011⟩,
   ⟨⟨⟨false, 58313562965166⟩, ⟨false, 58313562965169⟩⟩, ⟨⟨true, 339169198045877⟩, ⟨true, 339169198045875⟩⟩⟩, ⟨⟨⟨false, 1084425268850324118⟩, ⟨false, 1084425268850324125⟩⟩, ⟨⟨true, 391471368127757365⟩, ⟨true, 391471368127757357⟩⟩⟩,
   ⟨false, 4090588498375999488⟩, ⟨false, 5668501053901897728⟩, ⟨false, 2834250526950948864⟩,
   ⟨false, 12192728495937641⟩, ⟨false, 54142129803⟩⟩,
  ⟨⟨⟨false, 3208814734501478400⟩, ⟨false, 3208814734501478400⟩⟩, ⟨false, 326392467994881⟩, ⟨false, 431071618050731⟩,
   ⟨⟨⟨false, 69006814493469⟩, ⟨false, 69006814493472⟩⟩, ⟨⟨true, 319014267261924⟩, ⟨true, 319014267261922⟩⟩⟩, ⟨⟨⟨false, 1083850661206613102⟩, ⟨false, 1083850661206613109⟩⟩, ⟨⟨true, 393059461133940205⟩, ⟨true, 393059461133940197⟩⟩⟩,
   ⟨false, 4142697283584000000⟩, ⟨false, 5764984012800000000⟩, ⟨false, 2882492006400000000⟩,
   ⟨false, 14313133462812435⟩, ⟨false, 66296994761⟩⟩,
  ⟨⟨⟨false, 3222325533383589888⟩, ⟨false, 3222325533383589888⟩⟩, ⟨false, 308655941121670⟩, ⟨false, 410607038409387⟩,
   ⟨⟨⟨false, 78095069984247⟩, ⟨false, 78095069984250⟩⟩, ⟨⟨true, 298612876536207⟩, ⟨true, 298612876536205⟩⟩⟩, ⟨⟨⟨false, 1083273727872106526⟩, ⟨false, 1083273727872106533⟩⟩, ⟨⟨true, 394646710726169824⟩, ⟨true, 394646710726169816⟩⟩⟩,
   ⟨false, 4195246732436570112⟩, ⟨false, 5862693431754620928⟩, ⟨false, 2931346715877310464⟩,
   ⟨false, 16790976687539267⟩, ⟨false, 81111563748⟩⟩,
  ⟨⟨⟨false, 3235836332265701376⟩, ⟨false, 3235836332265701376⟩⟩, ⟨false, 290935122631949⟩, ⟨false, 389827047107243⟩,
   ⟨⟨⟨false, 85578419170590⟩, ⟨false, 85578419170593⟩⟩, ⟨⟨true, 278063984997545⟩, ⟨true, 278063984997543⟩⟩⟩, ⟨⟨⟨false, 1082694470084768798⟩, ⟨false, 1082694470084768805⟩⟩, ⟨⟨true, 396233113498578702⟩, ⟨true, 396233113498578694⟩⟩⟩,
   ⟨false, 4248238700359581696⟩, ⟨false, 5961639660563202048⟩, ⟨false, 2980819830281601024⟩,
   ⟨false, 19684621336057427⟩, ⟨false, 99152855102⟩⟩
]

def n4NodeChunk15 : List N4NodeConst := [
  ⟨⟨⟨false, 3249347131147812864⟩, ⟨false, 3249347131147812864⟩⟩, ⟨false, 273229088132151⟩, ⟨false, 368730033531563⟩,
   ⟨⟨⟨false, 91462389276851⟩, ⟨false, 91462389276855⟩⟩, ⟨⟨true, 257466048147556⟩, ⟨true, 257466048147554⟩⟩⟩, ⟨⟨⟨false, 1082112889087552063⟩, ⟨false, 1082112889087552070⟩⟩, ⟨⟨true, 397818666047116392⟩, ⟨true, 397818666047116384⟩⟩⟩,
   ⟨false, 4301675042778906624⟩, ⟨false, 6061833092509728768⟩, ⟨false, 3030916546254864384⟩,
   ⟨false, 23061654282435908⟩, ⟨false, 121105605743⟩⟩,
  ⟨⟨⟨false, 3262857930029924352⟩, ⟨false, 3262857930029924352⟩⟩, ⟨false, 255536918005264⟩, ⟨false, 347314387069611⟩,
   ⟨⟨⟨false, 95757901194452⟩, ⟨false, 95757901194455⟩⟩, ⟨⟨true, 236916738162083⟩, ⟨true, 236916738162081⟩⟩⟩, ⟨⟨⟨false, 1081528986128393533⟩, ⟨false, 1081528986128393540⟩⟩, ⟨⟨true, 399403364969556830⟩, ⟨true, 399403364969556822⟩⟩⟩,
   ⟨false, 4355557615120416768⟩, ⟨false, 6163284164364730368⟩, ⟨false, 3081642082182365184⟩,
   ⟨false, 27000295900631145⟩, ⟨false, 147796059914⟩⟩,
  ⟨⟨⟨false, 3276368728912035840⟩, ⟨false, 3276368728912035840⟩⟩, ⟨false, 237857697103311⟩, ⟨false, 325578497108651⟩,
   ⟨⟨⟨false, 98481211850148⟩, ⟨false, 98481211850151⟩⟩, ⟨⟨true, 216512667027091⟩, ⟨true, 216512667027088⟩⟩⟩, ⟨⟨⟨false, 1080942762460212811⟩, ⟨false, 1080942762460212818⟩⟩, ⟨⟨true, 400987206865505636⟩, ⟨true, 400987206865505628⟩⟩⟩,
   ⟨false, 4409888272809984000⟩, ⟨false, 6266003356385280000⟩, ⟨false, 3133001678192640000⟩,
   ⟨false, 31591018074901129⟩, ⟨false, 180220434835⟩⟩,
  ⟨⟨⟨false, 3289879527794147328⟩, ⟨false, 3289879527794147328⟩⟩, ⟨false, 220190514453266⟩, ⟨false, 303520753035947⟩,
   ⟨⟨⟨false, 99653842929001⟩, ⟨false, 99653842929004⟩⟩, ⟨⟨true, 196349113173328⟩, ⟨true, 196349113173326⟩⟩⟩, ⟨⟨⟨false, 1080354219340909195⟩, ⟨false, 1080354219340909202⟩⟩, ⟨⟨true, 402570188336407410⟩, ⟨true, 402570188336407402⟩⟩⟩,
   ⟨false, 4464668871273480192⟩, ⟨false, 6370001192314994688⟩, ⟨false, 3185000596157497344⟩,
   ⟨false, 36938400118788153⟩, ⟨false, 219578957385⟩⟩,
  ⟨⟨⟨false, 3303390326676258816⟩, ⟨false, 3303390326676258816⟩⟩, ⟨false, 202534462945867⟩, ⟨false, 281139544238763⟩,
   ⟨⟨⟨false, 99302496145646⟩, ⟨false, 99302496145650⟩⟩, ⟨⟨true, 176519752265358⟩, ⟨true, 176519752265355⟩⟩⟩, ⟨⟨⟨false, 1079763358033358990⟩, ⟨false, 1079763358033358997⟩⟩, ⟨⟨true, 404152305985553021⟩, ⟨true, 404152305985553013⟩⟩⟩,
   ⟨false, 4519901265936777216⟩, ⟨false, 6475288239384035328⟩, ⟨false, 3237644119692017664⟩,
   ⟨false, 43163256375839512⟩, ⟨false, 267316532015⟩⟩,
  ⟨⟨⟨false, 3316901125558370304⟩, ⟨false, 3316901125558370304⟩⟩, ⟨false, 184888639050025⟩, ⟨false, 258433260104363⟩,
   ⟨⟨⟨false, 97458955288621⟩, ⟨false, 97458955288625⟩⟩, ⟨⟨true, 157116392790312⟩, ⟨true, 157116392790309⟩⟩⟩, ⟨⟨⟨false, 1079170179805412786⟩, ⟨false, 1079170179805412793⟩⟩, ⟨⟨true, 405733556418086898⟩, ⟨true, 405733556418086890⟩⟩⟩,
   ⟨false, 4575587312225746944⟩, ⟨false, 6581875108309106688⟩, ⟨false, 3290937554154553344⟩,
   ⟨false, 50405073899582087⟩, ⟨false, 325171296210⟩⟩,
  ⟨⟨⟨false, 3330411924440481792⟩, ⟨false, 3330411924440481792⟩⟩, ⟨false, 167252142507394⟩, ⟨false, 235400290020011⟩,
   ⟨⟨⟨false, 94159975292870⟩, ⟨false, 94159975292874⟩⟩, ⟨⟨true, 138228717080156⟩, ⟨true, 138228717080153⟩⟩⟩, ⟨⟨⟨false, 1078574685929892752⟩, ⟨false, 1078574685929892759⟩⟩, ⟨⟨true, 407313936241014318⟩, ⟨true, 407313936241014310⟩⟩⟩,
   ⟨false, 4631728865566261248⟩, ⟨false, 6689772453293457408⟩, ⟨false, 3344886226646728704⟩,
   ⟨false, 58824803844714298⟩, ⟨false, 395232551111⟩⟩,
  ⟨⟨⟨false, 3343922723322593280⟩, ⟨false, 3343922723322593280⟩⟩, ⟨false, 149624076045816⟩, ⟨false, 212039023372971⟩,
   ⟨⟨⟨false, 89447158625585⟩, ⟨false, 89447158625588⟩⟩, ⟨⟨true, 119944028388091⟩, ⟨true, 119944028388088⟩⟩⟩, ⟨⟨⟨false, 1077976877684589892⟩, ⟨false, 1077976877684589899⟩⟩, ⟨⟨true, 408893442063208680⟩, ⟨true, 408893442063208672⟩⟩⟩,
   ⟨false, 4688327781384192000⟩, ⟨false, 6798990972026880000⟩, ⟨false, 3399495486013440000⟩,
   ⟨false, 68608056123500581⟩, ⟨false, 480009827620⟩⟩,
  ⟨⟨⟨false, 3357433522204704768⟩, ⟨false, 3357433522204704768⟩⟩, ⟨false, 132003545091212⟩, ⟨false, 188347849550507⟩,
   ⟨⟨⟨false, 83366819299676⟩, ⟨false, 83366819299680⟩⟩, ⟨⟨true, 102347004625286⟩, ⟨true, 102347004625284⟩⟩⟩, ⟨⟨⟨false, 1077376756352261304⟩, ⟨false, 1077376756352261311⟩⟩, ⟨⟨true, 410472070495418785⟩, ⟨true, 410472070495418777⟩⟩⟩,
   ⟨false, 4745385915105411072⟩, ⟨false, 6909541405685710848⟩, ⟨false, 3454770702842855424⟩,
   ⟨false, 79968753577880226⟩, ⟨false, 582515169547⟩⟩,
  ⟨⟨⟨false, 3370944321086816256⟩, ⟨false, 3370944321086816256⟩⟩, ⟨false, 114389657472447⟩, ⟨false, 164325157939883⟩,
   ⟨⟨⟨false, 75969834857799⟩, ⟨false, 75969834857802⟩⟩, ⟨⟨true, 85519459348305⟩, ⟨true, 85519459348302⟩⟩⟩, ⟨⟨⟨false, 1076774323220627441⟩, ⟨false, 1076774323220627448⟩⟩, ⟨⟨true, 412049818150276110⟩, ⟨true, 412049818150276102⟩⟩⟩,
   ⟨false, 4802905122155790336⟩, ⟨false, 7021434538932830208⟩, ⟨false, 3510717269466415104⟩,
   ⟨false, 93153309486331452⟩, ⟨false, 706361093539⟩⟩,
  ⟨⟨⟨false, 3384455119968927744⟩, ⟨false, 3384455119968927744⟩⟩, ⟨false, 96781523135370⟩, ⟨false, 139969337928363⟩,
   ⟨⟨⟨false, 67311486697534⟩, ⟨false, 67311486697537⟩⟩, ⟨⟨true, 69540110570351⟩, ⟨true, 69540110570348⟩⟩⟩, ⟨⟨⟨false, 1076169579582369331⟩, ⟨false, 1076169579582369338⟩⟩, ⟨⟨true, 413626681642302072⟩, ⟨true, 413626681642302064⟩⟩⟩,
   ⟨false, 4860887257961201664⟩, ⟨false, 7134681199917662208⟩, ⟨false, 3567340599958831104⟩,
   ⟨false, 108445400774359767⟩, ⟨false, 855877130477⟩⟩,
  ⟨⟨⟨false, 3397965918851039232⟩, ⟨false, 3397965918851039232⟩⟩, ⟨false, 79178253867191⟩, ⟨false, 115278778903211⟩,
   ⟨⟨⟨false, 57451289135249⟩, ⟨false, 57451289135252⟩⟩, ⟨⟨true, 54484357951059⟩, ⟨true, 54484357951056⟩⟩⟩, ⟨⟨⟨false, 1075562526735125812⟩, ⟨false, 1075562526735125819⟩⟩, ⟨⟨true, 415202657587915301⟩, ⟨true, 415202657587915293⟩⟩⟩,
   ⟨false, 4919334177947516928⟩, ⟨false, 7249292260276174848⟩, ⟨false, 3624646130138087424⟩,
   ⟨false, 126171418951074740⟩, ⟨false, 1036248376136⟩⟩,
  ⟨⟨⟨false, 3411476717733150720⟩, ⟨false, 3411476717733150720⟩⟩, ⟨false, 61578962997318⟩, ⟨false, 90251870251691⟩,
   ⟨⟨⟨false, 46452807632180⟩, ⟨false, 46452807632182⟩⟩, ⟨⟨true, 40424068899790⟩, ⟨true, 40424068899787⟩⟩⟩, ⟨⟨⟨false, 1074953165981490748⟩, ⟨false, 1074953165981490755⟩⟩, ⟨⟨true, 416777742605438888⟩, ⟨true, 416777742605438880⟩⟩⟩,
   ⟨false, 4978247737540608000⟩, ⟨false, 7365278635130880000⟩, ⟨false, 3682639317565440000⟩,
   ⟨false, 146706691688843518⟩, ⟨false, 1253680093531⟩⟩,
  ⟨⟨⟨false, 3424987516615262208⟩, ⟨false, 3424987516615262208⟩⟩, ⟨false, 43982765128570⟩, ⟨false, 64887001361067⟩,
   ⟨⟨⟨false, 34383466631245⟩, ⟨false, 34383466631249⟩⟩, ⟨⟨true, 27427374106478⟩, ⟨true, 27427374106475⟩⟩⟩, ⟨⟨⟨false, 1074341498629010230⟩, ⟨false, 1074341498629010237⟩⟩, ⟨⟨true, 418351933315107653⟩, ⟨true, 418351933315107645⟩⟩⟩,
   ⟨false, 5037629792166346752⟩, ⟨false, 7482651283090833408⟩, ⟨false, 3741325641545416704⟩,
   ⟨false, 170482580252013090⟩, ⟨false, 1515593131067⟩⟩,
  ⟨⟨⟨false, 3438498315497373696⟩, ⟨false, 3438498315497373696⟩⟩, ⟨false, 26388775846674⟩, ⟨false, 39182561618603⟩,
   ⟨⟨⟨false, 21314347477172⟩, ⟨false, 21314347477176⟩⟩, ⟨⟨true, 15558472991989⟩, ⟨true, 15558472991985⟩⟩⟩, ⟨⟨⟨false, 1073727525990179771⟩, ⟨false, 1073727525990179778⟩⟩, ⟨⟨true, 419925226339075386⟩, ⟨true, 419925226339075378⟩⟩⟩,
   ⟨false, 5097482197250605056⟩, ⟨false, 7601421206251634688⟩, ⟨false, 3800710603125817344⟩,
   ⟨false, 197994571835994562⟩, ⟨false, 1830855767472⟩⟩,
  ⟨⟨⟨false, 3452009114379485184⟩, ⟨false, 3452009114379485184⟩⟩, ⟨false, 8796111437805⟩, ⟨false, 13136940411563⟩,
   ⟨⟨⟨false, 7319976915389⟩, ⟨false, 7319976915394⟩⟩, ⟨⟨true, 4877449546743⟩, ⟨true, 4877449546736⟩⟩⟩, ⟨⟨⟨false, 1073111249382441496⟩, ⟨false, 1073111249382441503⟩⟩, ⟨⟨true, 421497618301422108⟩, ⟨true, 421497618301422100⟩⟩⟩,
   ⟨false, 5157806808219254784⟩, ⟨false, 7721599450195427328⟩, ⟨false, 3860799725097713664⟩,
   ⟨false, 229811501491774622⟩, ⟨false, 2210058587587⟩⟩
]


private theorem computeN4NodeChunk00_eq :
    buildOptionListRangeAux computeN4NodeConst 16 0 = some n4NodeChunk00 := by
  prawitz_kernel_eq_rfl

private theorem computeN4NodeChunk01_eq :
    buildOptionListRangeAux computeN4NodeConst 16 16 = some n4NodeChunk01 := by
  prawitz_kernel_eq_rfl

private theorem computeN4NodeChunk02_eq :
    buildOptionListRangeAux computeN4NodeConst 16 32 = some n4NodeChunk02 := by
  prawitz_kernel_eq_rfl

private theorem computeN4NodeChunk03_eq :
    buildOptionListRangeAux computeN4NodeConst 16 48 = some n4NodeChunk03 := by
  prawitz_kernel_eq_rfl

private theorem computeN4NodeChunk04_eq :
    buildOptionListRangeAux computeN4NodeConst 16 64 = some n4NodeChunk04 := by
  prawitz_kernel_eq_rfl

private theorem computeN4NodeChunk05_eq :
    buildOptionListRangeAux computeN4NodeConst 16 80 = some n4NodeChunk05 := by
  prawitz_kernel_eq_rfl

private theorem computeN4NodeChunk06_eq :
    buildOptionListRangeAux computeN4NodeConst 16 96 = some n4NodeChunk06 := by
  prawitz_kernel_eq_rfl

private theorem computeN4NodeChunk07_eq :
    buildOptionListRangeAux computeN4NodeConst 16 112 = some n4NodeChunk07 := by
  prawitz_kernel_eq_rfl

private theorem computeN4NodeChunk08_eq :
    buildOptionListRangeAux computeN4NodeConst 16 128 = some n4NodeChunk08 := by
  prawitz_kernel_eq_rfl

private theorem computeN4NodeChunk09_eq :
    buildOptionListRangeAux computeN4NodeConst 16 144 = some n4NodeChunk09 := by
  prawitz_kernel_eq_rfl

private theorem computeN4NodeChunk10_eq :
    buildOptionListRangeAux computeN4NodeConst 16 160 = some n4NodeChunk10 := by
  prawitz_kernel_eq_rfl

private theorem computeN4NodeChunk11_eq :
    buildOptionListRangeAux computeN4NodeConst 16 176 = some n4NodeChunk11 := by
  prawitz_kernel_eq_rfl

private theorem computeN4NodeChunk12_eq :
    buildOptionListRangeAux computeN4NodeConst 16 192 = some n4NodeChunk12 := by
  prawitz_kernel_eq_rfl

private theorem computeN4NodeChunk13_eq :
    buildOptionListRangeAux computeN4NodeConst 16 208 = some n4NodeChunk13 := by
  prawitz_kernel_eq_rfl

private theorem computeN4NodeChunk14_eq :
    buildOptionListRangeAux computeN4NodeConst 16 224 = some n4NodeChunk14 := by
  prawitz_kernel_eq_rfl

private theorem computeN4NodeChunk15_eq :
    buildOptionListRangeAux computeN4NodeConst 16 240 = some n4NodeChunk15 := by
  prawitz_kernel_eq_rfl


def n4NodeConstList : List N4NodeConst :=
  n4NodeChunk00 ++ n4NodeChunk01 ++ n4NodeChunk02 ++ n4NodeChunk03 ++
  n4NodeChunk04 ++ n4NodeChunk05 ++ n4NodeChunk06 ++ n4NodeChunk07 ++
  n4NodeChunk08 ++ n4NodeChunk09 ++ n4NodeChunk10 ++ n4NodeChunk11 ++
  n4NodeChunk12 ++ n4NodeChunk13 ++ n4NodeChunk14 ++ n4NodeChunk15

theorem computeN4NodeConstList_eq : computeN4NodeConstList = some n4NodeConstList := by
  unfold computeN4NodeConstList n4NodeConstList
  have h01 := buildOptionListRangeAux_add computeN4NodeConst 16 16 0
    computeN4NodeChunk00_eq computeN4NodeChunk01_eq
  have h02 := buildOptionListRangeAux_add computeN4NodeConst 32 16 0
    h01 computeN4NodeChunk02_eq
  have h03 := buildOptionListRangeAux_add computeN4NodeConst 48 16 0
    h02 computeN4NodeChunk03_eq
  have h04 := buildOptionListRangeAux_add computeN4NodeConst 64 16 0
    h03 computeN4NodeChunk04_eq
  have h05 := buildOptionListRangeAux_add computeN4NodeConst 80 16 0
    h04 computeN4NodeChunk05_eq
  have h06 := buildOptionListRangeAux_add computeN4NodeConst 96 16 0
    h05 computeN4NodeChunk06_eq
  have h07 := buildOptionListRangeAux_add computeN4NodeConst 112 16 0
    h06 computeN4NodeChunk07_eq
  have h08 := buildOptionListRangeAux_add computeN4NodeConst 128 16 0
    h07 computeN4NodeChunk08_eq
  have h09 := buildOptionListRangeAux_add computeN4NodeConst 144 16 0
    h08 computeN4NodeChunk09_eq
  have h10 := buildOptionListRangeAux_add computeN4NodeConst 160 16 0
    h09 computeN4NodeChunk10_eq
  have h11 := buildOptionListRangeAux_add computeN4NodeConst 176 16 0
    h10 computeN4NodeChunk11_eq
  have h12 := buildOptionListRangeAux_add computeN4NodeConst 192 16 0
    h11 computeN4NodeChunk12_eq
  have h13 := buildOptionListRangeAux_add computeN4NodeConst 208 16 0
    h12 computeN4NodeChunk13_eq
  have h14 := buildOptionListRangeAux_add computeN4NodeConst 224 16 0
    h13 computeN4NodeChunk14_eq
  have h15 := buildOptionListRangeAux_add computeN4NodeConst 240 16 0
    h14 computeN4NodeChunk15_eq
  simpa [List.append_assoc] using h15

private theorem buildListRangeAux_length {α : Type} (f : Nat → α) (rem idx : Nat) :
    (buildListRangeAux f rem idx).length = rem := by
  induction rem generalizing idx with
  | zero => rfl
  | succ rem' ih => simp [buildListRangeAux, ih]

private theorem buildListRangeAux_getElem {α : Type} (f : Nat → α) (rem idx k : Nat)
    (hk : k < rem) :
    (buildListRangeAux f rem idx)[k]'(by rw [buildListRangeAux_length]; exact hk) =
      f (idx + k) := by
  induction rem generalizing idx k with
  | zero => omega
  | succ rem' ih =>
    cases k with
    | zero => simp [buildListRangeAux]
    | succ k' =>
      simp only [buildListRangeAux, Nat.add_eq, List.getElem_cons_succ]
      rw [ih (idx + 1) k' (by omega)]
      congr 1; omega

theorem n4TwoPhiFineList_length : n4TwoPhiFineList.length = 229 := by
  rw [← computeN4TwoPhiFineList_eq]; exact buildListRangeAux_length _ 229 0

theorem n4TwoPhiFineList_mem (r : Nat) (hr : r < 229) :
    (n4TwoPhiFineList[r]'(by rw [n4TwoPhiFineList_length]; exact hr)).mem
      (2 * gaussianCDF ((-4 + (r : ℝ) / 32) / 2)) := by
  have heq : n4TwoPhiFineList[r]'(by rw [n4TwoPhiFineList_length]; exact hr) =
      gaussTwoPhiFineChecked r := by
    have h1 := buildListRangeAux_getElem gaussTwoPhiFineChecked 229 0 r hr
    rw [Nat.zero_add] at h1
    simpa [← computeN4TwoPhiFineList_eq, computeN4TwoPhiFineList] using h1
  rw [heq]
  exact gaussTwoPhiFineChecked_mem r

private theorem buildOptionListRangeAux_spec {α : Type} (f : Nat → Option α)
    (rem idx : Nat) {xs : List α}
    (h : buildOptionListRangeAux f rem idx = some xs) :
    ∃ (hlen : xs.length = rem), ∀ k : Nat, (hk : k < rem) →
      f (idx + k) = some (xs[k]'(by omega)) := by
  induction rem generalizing idx xs with
  | zero =>
    unfold buildOptionListRangeAux at h
    injection h with hxs
    subst hxs
    exact ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ rem' ih =>
    unfold buildOptionListRangeAux at h
    obtain ⟨x, hf, hrest_eq⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hrest, hcons⟩ := Option.bind_eq_some_iff.mp hrest_eq
    injection hcons with hxs
    subst hxs
    obtain ⟨hlen, hget⟩ := ih (Nat.add idx 1) hrest
    refine ⟨by simp [hlen], fun k hk => ?_⟩
    cases k with
    | zero => simpa using hf
    | succ k' =>
      simp only [List.getElem_cons_succ]
      have h1 := hget k' (by omega)
      rwa [show Nat.add idx 1 + k' = idx + (k' + 1) by simp only [Nat.add_eq]; omega] at h1

theorem n4NodeConstList_length : n4NodeConstList.length = 256 :=
  (buildOptionListRangeAux_spec computeN4NodeConst 256 0 computeN4NodeConstList_eq).1

theorem n4NodeConstList_valid (j : Fin 256) :
    (n4NodeConstList[j.val]'(by rw [n4NodeConstList_length]; exact j.isLt)).ValidAt j := by
  have hspec := (buildOptionListRangeAux_spec computeN4NodeConst 256 0
    computeN4NodeConstList_eq).2 j.val j.isLt
  rw [Nat.zero_add] at hspec
  exact computeN4NodeConst_sound j hspec

end BerryEsseen
