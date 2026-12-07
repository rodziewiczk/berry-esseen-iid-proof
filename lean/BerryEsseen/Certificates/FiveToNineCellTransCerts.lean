module

public import BerryEsseen.Certificates.FiveToNineCellDefs
public import BerryEsseen.Certificates.FiveCount002Helpers
public import BerryEsseen.Probability.FiveToNineCountBounds

/-!
# Soundness of `Quad4`/`Grid16` Containers & `O(1)` Transcendental Lookups (`n = 5..9`)

Proves real-arithmetic soundness for Section 1 (`Quad4`, `Grid16`, `listGetOpt`, `buildList0ToN`,
`diAbs5To9`, `mulNonnegIccLoDI`, `mulNonnegIccHiDI`, `divIccPosDI`, `rpow32HiCheckedDI`,
`uratMidReduced`, `uratOneSubReduced`) and Section 2 (`lookupTransDI`, `gaussCDFLoFastDI`,
`gaussPDFAbsFastDI`, `expNegHiFastDI`, `expNonnegIvalFastDI`, `expNegIvalFastDI`,
`expSignedPtFastDI`, `expQuadRemPtFastDI`, `expQuadRemIvalFastDI`) of `FiveToNineCellDefs.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. `Quad4`, `Grid16`, `listGetOpt`, and Interval Helper Soundness -/

@[simp] theorem Quad4.get_const {α : Type} (c : α) (i : Fin 4) :
    (Quad4.const c).get i = c := by
  fin_cases i <;> rfl

@[simp] theorem Quad4.get_map {α β : Type} (f : α → β) (q : Quad4 α) (i : Fin 4) :
    (q.map f).get i = f (q.get i) := by
  fin_cases i <;> rfl

@[simp] theorem Quad4.get_zipWith {α β γ : Type} (f : α → β → γ)
    (a : Quad4 α) (b : Quad4 β) (i : Fin 4) :
    (Quad4.zipWith f a b).get i = f (a.get i) (b.get i) := by
  fin_cases i <;> rfl

@[simp] theorem Quad4.get_zipWith3 {α β γ δ : Type} (f : α → β → γ → δ)
    (a : Quad4 α) (b : Quad4 β) (c : Quad4 γ) (i : Fin 4) :
    (Quad4.zipWith3 f a b c).get i = f (a.get i) (b.get i) (c.get i) := by
  fin_cases i <;> rfl

theorem Quad4.all_eq_true_iff {α : Type} (p : α → Bool) (q : Quad4 α) :
    q.all p = true ↔ ∀ i : Fin 4, p (q.get i) = true := by
  unfold Quad4.all
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro h
    exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩

@[simp] theorem Grid16.get_const {α : Type} (c : α) (ij : Fin 4 × Fin 4) :
    Grid16.get (Grid16.const c) ij = c := by
  rcases ij with ⟨i, j⟩
  simp [Grid16.get, Grid16.const]

@[simp] theorem Grid16.get_map {α β : Type} (f : α → β) (g : Grid16 α) (ij : Fin 4 × Fin 4) :
    Grid16.get (Grid16.map f g) ij = f (Grid16.get g ij) := by
  rcases ij with ⟨i, j⟩
  simp [Grid16.get, Grid16.map]

@[simp] theorem Grid16.get_zipWith {α β γ : Type} (f : α → β → γ)
    (a : Grid16 α) (b : Grid16 β) (ij : Fin 4 × Fin 4) :
    Grid16.get (Grid16.zipWith f a b) ij = f (Grid16.get a ij) (Grid16.get b ij) := by
  rcases ij with ⟨i, j⟩
  simp [Grid16.get, Grid16.zipWith]

@[simp] theorem Grid16.get_zipWith3 {α β γ δ : Type} (f : α → β → γ → δ)
    (a : Grid16 α) (b : Grid16 β) (c : Grid16 γ) (ij : Fin 4 × Fin 4) :
    Grid16.get (Grid16.zipWith3 f a b c) ij =
      f (Grid16.get a ij) (Grid16.get b ij) (Grid16.get c ij) := by
  rcases ij with ⟨i, j⟩
  simp [Grid16.get, Grid16.zipWith3]

@[simp] theorem Grid16.get_product {α β γ : Type} (f : α → β → γ)
    (t0 : Quad4 α) (t1 : Quad4 β) (ij : Fin 4 × Fin 4) :
    Grid16.get (Grid16.product f t0 t1) ij = f (t0.get ij.1) (t1.get ij.2) := by
  rcases ij with ⟨i, j⟩
  simp [Grid16.get, Grid16.product]

theorem Grid16.all_eq_true_iff {α : Type} (p : α → Bool) (g : Grid16 α) :
    Grid16.all p g = true ↔ ∀ ij : Fin 4 × Fin 4, p (Grid16.get g ij) = true := by
  unfold Grid16.all
  rw [Quad4.all_eq_true_iff]
  simp_rw [Quad4.all_eq_true_iff]
  constructor
  · intro h ⟨i, j⟩; exact h i j
  · intro h i j; exact h (i, j)

theorem listGetOpt_buildListCountAux {α : Type} (f : Nat → α) :
    ∀ (rem idx k : Nat),
      (k < rem → listGetOpt (buildListCountAux f rem idx) k = some (f (idx + k))) ∧
      (∀ v, listGetOpt (buildListCountAux f rem idx) k = some v → k < rem ∧ v = f (idx + k))
  | 0, _, _ => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ h => by cases h⟩
  | rem + 1, idx, 0 => by
    simp [buildListCountAux, listGetOpt]
  | rem + 1, idx, k + 1 => by
    unfold buildListCountAux listGetOpt
    obtain ⟨ih1, ih2⟩ := listGetOpt_buildListCountAux f rem (Nat.add idx 1) k
    have hadd : Nat.add idx 1 + k = idx + (k + 1) := by change idx + 1 + k = idx + (k + 1); omega
    constructor
    · intro hk
      rw [ih1 (by omega), hadd]
    · intro v hv
      obtain ⟨hlt, heq⟩ := ih2 v hv
      exact ⟨by omega, heq.trans (by rw [hadd])⟩

theorem listGetOpt_buildList0ToN_of_le {α : Type} (f : Nat → α) {n j : Nat} (hj : j ≤ n) :
    listGetOpt (buildList0ToN f n) j = some (f j) := by
  unfold buildList0ToN
  have h := (listGetOpt_buildListCountAux f (Nat.add n 1) 0 j).1 (by change j < n + 1; omega)
  simpa using h

theorem eq_of_listGetOpt_buildList0ToN {α : Type} {f : Nat → α} {n j : Nat} {v : α}
    (h : listGetOpt (buildList0ToN f n) j = some v) :
    j ≤ n ∧ v = f j := by
  unfold buildList0ToN at h
  obtain ⟨hlt, heq⟩ := (listGetOpt_buildListCountAux f (Nat.add n 1) 0 j).2 v h
  exact ⟨by change j < n + 1 at hlt; omega, by simpa using heq⟩

theorem listGetOpt_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (j : Nat), listGetOpt (xs.map f) j = (listGetOpt xs j).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, j + 1 => listGetOpt_map f xs j

theorem listGetOpt_mem {α : Type} :
    ∀ {xs : List α} {j : Nat} {v : α}, listGetOpt xs j = some v → v ∈ xs
  | [], _, _, h => by cases h
  | x :: _, 0, v, h => by injection h with hx; subst hx; exact List.Mem.head _
  | _ :: xs, j + 1, v, h => List.Mem.tail _ (listGetOpt_mem h)

@[simp] theorem ptDI_mem_self (s : SInt) : (ptDI s).mem s.toReal :=
  ⟨le_rfl, le_rfl⟩

theorem sint_false_toReal (m : Nat) :
    (⟨false, m⟩ : SInt).toReal = (m : ℝ) / ((2 : ℝ) ^ 60) := by
  unfold SInt.toReal SInt.toInt prawitzGridScale
  norm_num

theorem sint_true_toReal (m : Nat) :
    (⟨true, m⟩ : SInt).toReal = -((m : ℝ) / ((2 : ℝ) ^ 60)) := by
  unfold SInt.toReal SInt.toInt prawitzGridScale
  rcases m with _ | k
  · norm_num
  · simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_div]
    norm_num

theorem sint_toReal_abs_eq (s : SInt) :
    (⟨false, s.mag⟩ : SInt).toReal = |s.toReal| :=
  SInt.toReal_absVal s

theorem sint_maxZero_mag_toReal (s : SInt) :
    ((SInt.maxZero s).mag : ℝ) / ((2 : ℝ) ^ 60) = max 0 s.toReal := by
  rw [← SInt.toReal_maxZero]
  rcases s with ⟨an, am⟩
  cases an
  · exact (sint_false_toReal am).symm
  · dsimp [SInt.maxZero]
    rw [SInt.toReal_zero]
    simp [SInt.zero]

private theorem sint_toReal_of_neg_false {s : SInt} (h : (!s.neg) = true) :
    s.toReal = (s.mag : ℝ) / (2 : ℝ) ^ 60 := by
  rcases s with ⟨ng, mg⟩
  cases ng
  · exact sint_false_toReal mg
  · simp at h

private theorem sint_toReal_eq_mag_of_nonneg {s : SInt} (hs : 0 ≤ s.toReal) :
    s.toReal = (s.mag : ℝ) / (2 : ℝ) ^ 60 := by
  rcases s with ⟨ng, mg⟩
  cases ng
  · exact sint_false_toReal mg
  · rw [sint_true_toReal] at hs ⊢
    have hnn : (0 : ℝ) ≤ (mg : ℝ) / (2 : ℝ) ^ 60 := by positivity
    linarith

theorem mem_diAbs5To9 {d : DInterval} {x : ℝ} (hx : d.mem x) :
    (diAbs5To9 d).mem |x| := by
  unfold diAbs5To9
  rcases d with ⟨⟨lneg, lmag⟩, ⟨hneg, hmag⟩⟩
  cases lneg
  · simp only [Bool.not_false, ↓reduceIte]
    have h0 : 0 ≤ (⟨false, lmag⟩ : SInt).toReal := by rw [sint_false_toReal]; positivity
    rw [abs_of_nonneg (h0.trans hx.1)]
    exact hx
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hneg
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by rw [SInt.toReal_zero]; exact abs_nonneg x, ?_⟩
      rw [sint_false_toReal]
      have hl : -((lmag : ℝ) / (2 : ℝ) ^ 60) ≤ x := by
        have := hx.1; rwa [sint_true_toReal] at this
      have hh : x ≤ (hmag : ℝ) / (2 : ℝ) ^ 60 := by
        have := hx.2; rwa [sint_false_toReal] at this
      have hm1 : (lmag : ℝ) ≤ (Nat.max lmag hmag : ℝ) := by exact_mod_cast Nat.le_max_left lmag hmag
      have hm2 : (hmag : ℝ) ≤ (Nat.max lmag hmag : ℝ) := by exact_mod_cast Nat.le_max_right lmag hmag
      refine abs_le.mpr ⟨?_, ?_⟩
      · have : -((Nat.max lmag hmag : ℝ) / (2 : ℝ) ^ 60) ≤ -((lmag : ℝ) / (2 : ℝ) ^ 60) :=
          neg_le_neg (div_le_div_of_nonneg_right hm1 (by positivity))
        linarith
      · exact hh.trans (div_le_div_of_nonneg_right hm2 (by positivity))
    · simp only [↓reduceIte]
      have hh : x ≤ -((hmag : ℝ) / (2 : ℝ) ^ 60) := by
        have := hx.2; rwa [sint_true_toReal] at this
      have hl : -((lmag : ℝ) / (2 : ℝ) ^ 60) ≤ x := by
        have := hx.1; rwa [sint_true_toReal] at this
      have hx_neg : x ≤ 0 := by
        have : (0 : ℝ) ≤ (hmag : ℝ) / (2 : ℝ) ^ 60 := by positivity
        linarith
      rw [abs_of_nonpos hx_neg]
      exact ⟨by rw [sint_false_toReal]; linarith, by rw [sint_false_toReal]; linarith⟩

theorem mem_diMaxZero5To9 {d : DInterval} {x : ℝ} (hx : d.mem x) :
    (diMaxZero5To9 d).mem (max 0 x) := by
  unfold diMaxZero5To9 DInterval.mem
  rw [SInt.toReal_maxZero, SInt.toReal_maxZero]
  exact ⟨max_le_max le_rfl hx.1, max_le_max le_rfl hx.2⟩

theorem mem_diMin5To9 {a b : DInterval} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (diMin5To9 a b).mem (min x y) := by
  unfold diMin5To9 DInterval.mem
  rw [SInt.toReal_min, SInt.toReal_min]
  exact ⟨min_le_min hx.1 hy.1, min_le_min hx.2 hy.2⟩

theorem mem_diMax5To9 {a b : DInterval} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (diMax5To9 a b).mem (max x y) := by
  unfold diMax5To9 DInterval.mem
  rw [SInt.toReal_max, SInt.toReal_max]
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩

theorem mulNonnegIccLoDI_le {qLo qHi yLo : SInt} {q y : ℝ}
    (hq0 : 0 ≤ q) (hq : q ∈ Icc qLo.toReal qHi.toReal) (hy : yLo.toReal ≤ y) :
    (mulNonnegIccLoDI qLo qHi yLo).toReal ≤ q * y := by
  unfold mulNonnegIccLoDI
  rcases yLo with ⟨ng, mg⟩
  cases ng
  · simp only [Bool.not_false, ↓reduceIte]
    have hy0 : 0 ≤ (⟨false, mg⟩ : SInt).toReal := by rw [sint_false_toReal]; positivity
    have hm := (DInterval.mem_mul (ptDI_mem_self qLo) (ptDI_mem_self ⟨false, mg⟩)).1
    exact hm.trans ((mul_le_mul_of_nonneg_right hq.1 hy0).trans (mul_le_mul_of_nonneg_left hy hq0))
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hy_np : (⟨true, mg⟩ : SInt).toReal ≤ 0 := by
      rw [sint_true_toReal]
      have : (0 : ℝ) ≤ (mg : ℝ) / (2 : ℝ) ^ 60 := by positivity
      linarith
    have hm := (DInterval.mem_mul (ptDI_mem_self qHi) (ptDI_mem_self ⟨true, mg⟩)).1
    exact hm.trans ((mul_le_mul_of_nonpos_right hq.2 hy_np).trans (mul_le_mul_of_nonneg_left hy hq0))

theorem le_mulNonnegIccHiDI {qLo qHi yHi : SInt} {q y : ℝ}
    (hq0 : 0 ≤ q) (hq : q ∈ Icc qLo.toReal qHi.toReal) (hy : y ≤ yHi.toReal) :
    q * y ≤ (mulNonnegIccHiDI qLo qHi yHi).toReal := by
  unfold mulNonnegIccHiDI
  rcases yHi with ⟨ng, mg⟩
  cases ng
  · simp only [Bool.not_false, ↓reduceIte]
    have hy0 : 0 ≤ (⟨false, mg⟩ : SInt).toReal := by rw [sint_false_toReal]; positivity
    have hm := (DInterval.mem_mul (ptDI_mem_self qHi) (ptDI_mem_self ⟨false, mg⟩)).2
    exact (mul_le_mul_of_nonneg_left hy hq0).trans ((mul_le_mul_of_nonneg_right hq.2 hy0).trans hm)
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hy_np : (⟨true, mg⟩ : SInt).toReal ≤ 0 := by
      rw [sint_true_toReal]
      have : (0 : ℝ) ≤ (mg : ℝ) / (2 : ℝ) ^ 60 := by positivity
      linarith
    have hm := (DInterval.mem_mul (ptDI_mem_self qLo) (ptDI_mem_self ⟨true, mg⟩)).2
    exact (mul_le_mul_of_nonneg_left hy hq0).trans ((mul_le_mul_of_nonpos_right hq.1 hy_np).trans hm)

theorem mem_divIccPosDI {numI denI : DInterval} {num den : ℝ}
    (hpos : denI.posGuard = true) (hnum : numI.mem num) (hden : denI.mem den) :
    (divIccPosDI numI denI).mem (num / den) := by
  unfold divIccPosDI
  have hd_lo_pos : 0 < denI.lo.toReal := (DInterval.posGuard_iff denI).mp hpos
  have hd_pos : 0 < den := hd_lo_pos.trans_le hden.1
  have hd_hi_pos : 0 < denI.hi.toReal := hd_pos.trans_le hden.2
  have hlo_g : (ptDI denI.lo).posGuard = true := (DInterval.posGuard_iff _).mpr hd_lo_pos
  have hhi_g : (ptDI denI.hi).posGuard = true := (DInterval.posGuard_iff _).mpr hd_hi_pos
  have hinv_lo := DInterval.mem_invPos hlo_g (ptDI_mem_self denI.lo)
  have hinv_hi := DInterval.mem_invPos hhi_g (ptDI_mem_self denI.hi)
  have hinv_mem : (⟨(DInterval.invPos (ptDI denI.hi)).lo, (DInterval.invPos (ptDI denI.lo)).hi⟩ : DInterval).mem (1 / den) :=
    ⟨hinv_hi.1.trans (one_div_le_one_div_of_le hd_pos hden.2),
     (one_div_le_one_div_of_le hd_lo_pos hden.1).trans hinv_lo.2⟩
  simpa [div_eq_mul_inv] using DInterval.mem_mul hnum hinv_mem

theorem rpow32HiCheckedDI_sound {xHi out : SInt} {x : ℝ}
    (h : rpow32HiCheckedDI xHi = some out) (hx0 : 0 ≤ x) (hx_le : x ≤ xHi.toReal) :
    x ^ (3 / 2 : ℝ) ≤ out.toReal := by
  unfold rpow32HiCheckedDI at h
  obtain ⟨sqI, hsq, hout⟩ := Option.bind_eq_some_iff.mp h
  injection hout with hout_eq
  subst hout_eq
  have hxh : x ≤ (SInt.maxZero xHi).toReal := by
    rw [SInt.toReal_maxZero]; exact hx_le.trans (le_max_right 0 _)
  have hxh_nn : 0 ≤ (SInt.maxZero xHi).toReal := by rw [SInt.toReal_maxZero]; positivity
  have hsq_mem := mem_sqrtCheckedFast5To9 hsq (ptDI_mem_self (SInt.maxZero xHi))
  have hm := (DInterval.mem_mul (ptDI_mem_self (SInt.maxZero xHi)) (ptDI_mem_self sqI.hi)).2
  have hrpow_eq : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx0 (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hrpow_eq]
  have h1 : x * Real.sqrt x ≤ (SInt.maxZero xHi).toReal * Real.sqrt (SInt.maxZero xHi).toReal :=
    mul_le_mul hxh (Real.sqrt_le_sqrt hxh) (Real.sqrt_nonneg _) hxh_nn
  exact h1.trans ((mul_le_mul_of_nonneg_left hsq_mem.2 hxh_nn).trans hm)

theorem uratMidReduced_spec {a b : URat} (ha : a.valid = true) (hb : b.valid = true) :
    (uratMidReduced a b).valid = true ∧ (uratMidReduced a b).toReal = (a.toReal + b.toReal) / 2 := by
  unfold uratMidReduced
  have had : 1 ≤ a.den := Nat.le_of_ble_eq_true ha
  have hbd : 1 ≤ b.den := Nat.le_of_ble_eq_true hb
  have hden_pos : 0 < Nat.mul 2 (Nat.mul a.den b.den) := by
    change 0 < 2 * (a.den * b.den); positivity
  have hg_pos : 0 < Nat.gcd (Nat.add (Nat.mul a.num b.den) (Nat.mul b.num a.den))
      (Nat.mul 2 (Nat.mul a.den b.den)) :=
    Nat.gcd_pos_of_pos_right _ hden_pos
  have hg_beq :
      Nat.beq (Nat.gcd (Nat.add (Nat.mul a.num b.den) (Nat.mul b.num a.den))
        (Nat.mul 2 (Nat.mul a.den b.den))) 0 = false := by
    cases hb0 : Nat.beq (Nat.gcd (Nat.add (Nat.mul a.num b.den) (Nat.mul b.num a.den))
      (Nat.mul 2 (Nat.mul a.den b.den))) 0
    · rfl
    · have := Nat.beq_eq.mp hb0; omega
  dsimp only
  rw [hg_beq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  set num := Nat.add (Nat.mul a.num b.den) (Nat.mul b.num a.den)
  set den := Nat.mul 2 (Nat.mul a.den b.den)
  set g := Nat.gcd num den
  have hg_dvd_n : g ∣ num := Nat.gcd_dvd_left num den
  have hg_dvd_d : g ∣ den := Nat.gcd_dvd_right num den
  have hq_den : 1 ≤ Nat.div den g :=
    Nat.div_pos (Nat.le_of_dvd hden_pos hg_dvd_d) hg_pos
  refine ⟨by unfold URat.valid; exact Nat.ble_eq.mpr hq_den, ?_⟩
  unfold URat.toReal
  dsimp only
  have hn_eq : ((Nat.div num g : Nat) : ℝ) * (g : ℝ) = (num : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hg_dvd_n
  have hd_eq : ((Nat.div den g : Nat) : ℝ) * (g : ℝ) = (den : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hg_dvd_d
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hdR : ((Nat.div den g : Nat) : ℝ) ≠ 0 := by exact_mod_cast (by omega : Nat.div den g ≠ 0)
  have hadR : (a.den : ℝ) ≠ 0 := by exact_mod_cast (by omega : a.den ≠ 0)
  have hbdR : (b.den : ℝ) ≠ 0 := by exact_mod_cast (by omega : b.den ≠ 0)
  have hnum_cast : (num : ℝ) = (a.num : ℝ) * (b.den : ℝ) + (b.num : ℝ) * (a.den : ℝ) := by
    dsimp [num]; change ((a.num * b.den + b.num * a.den : Nat) : ℝ) = _; push_cast; ring
  have hden_cast : (den : ℝ) = 2 * ((a.den : ℝ) * (b.den : ℝ)) := by
    dsimp [den]; change ((2 * (a.den * b.den) : Nat) : ℝ) = _; push_cast; ring
  rw [div_eq_iff hdR]
  calc
    ((Nat.div num g : Nat) : ℝ) = (num : ℝ) / (g : ℝ) := by rw [← hn_eq]; field_simp [hgR]
    _ = (((a.num : ℝ) / (a.den : ℝ) + (b.num : ℝ) / (b.den : ℝ)) / 2) * ((den : ℝ) / (g : ℝ)) := by
      rw [hnum_cast, hden_cast]; field_simp [hadR, hbdR, hgR]
    _ = (((a.num : ℝ) / (a.den : ℝ) + (b.num : ℝ) / (b.den : ℝ)) / 2) * ((Nat.div den g : Nat) : ℝ) := by
      rw [← hd_eq]; field_simp [hgR]

theorem uratOneSubReduced_spec {pl : URat} (hpl : pl.valid = true) (hle1 : pl.toReal ≤ 1) :
    (uratOneSubReduced pl).valid = true ∧ (uratOneSubReduced pl).toReal = 1 - pl.toReal := by
  unfold uratOneSubReduced
  have hd1 : 1 ≤ pl.den := Nat.le_of_ble_eq_true hpl
  have hd_pos : 0 < pl.den := by omega
  have hnum_le_den : pl.num ≤ pl.den := by
    unfold URat.toReal at hle1
    have hdR : (0 : ℝ) < (pl.den : ℝ) := by exact_mod_cast hd_pos
    have hR : (pl.num : ℝ) ≤ (pl.den : ℝ) := by
      have := (div_le_one hdR).mp hle1; linarith
    exact_mod_cast hR
  have hg_pos : 0 < Nat.gcd (Nat.sub pl.den pl.num) pl.den :=
    Nat.gcd_pos_of_pos_right _ hd_pos
  have hg_beq : Nat.beq (Nat.gcd (Nat.sub pl.den pl.num) pl.den) 0 = false := by
    cases hb0 : Nat.beq (Nat.gcd (Nat.sub pl.den pl.num) pl.den) 0
    · rfl
    · have := Nat.beq_eq.mp hb0; omega
  dsimp only
  rw [hg_beq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  set num := Nat.sub pl.den pl.num
  set g := Nat.gcd num pl.den
  have hg_dvd_n : g ∣ num := Nat.gcd_dvd_left num pl.den
  have hg_dvd_d : g ∣ pl.den := Nat.gcd_dvd_right num pl.den
  have hq_den : 1 ≤ Nat.div pl.den g :=
    Nat.div_pos (Nat.le_of_dvd hd_pos hg_dvd_d) hg_pos
  refine ⟨by unfold URat.valid; exact Nat.ble_eq.mpr hq_den, ?_⟩
  unfold URat.toReal
  dsimp only
  have hn_eq : ((Nat.div num g : Nat) : ℝ) * (g : ℝ) = (num : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hg_dvd_n
  have hd_eq : ((Nat.div pl.den g : Nat) : ℝ) * (g : ℝ) = (pl.den : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hg_dvd_d
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hdR' : ((Nat.div pl.den g : Nat) : ℝ) ≠ 0 := by exact_mod_cast (by omega : Nat.div pl.den g ≠ 0)
  have hdR : (pl.den : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hnum_cast : (num : ℝ) = (pl.den : ℝ) - (pl.num : ℝ) := by
    dsimp [num]; change ((pl.den - pl.num : Nat) : ℝ) = _
    exact Nat.cast_sub hnum_le_den
  rw [div_eq_iff hdR']
  calc
    ((Nat.div num g : Nat) : ℝ) = (num : ℝ) / (g : ℝ) := by rw [← hn_eq]; field_simp [hgR]
    _ = (1 - (pl.num : ℝ) / (pl.den : ℝ)) * ((pl.den : ℝ) / (g : ℝ)) := by
      rw [hnum_cast]; field_simp [hdR, hgR]
    _ = (1 - (pl.num : ℝ) / (pl.den : ℝ)) * ((Nat.div pl.den g : Nat) : ℝ) := by
      rw [← hd_eq]; field_simp [hgR]

/-! ## 2. Certified `TransBinTree` Validity & Fast `O(1)` Transcendental Lookup Soundness -/

/-- Abstract validity invariant for `(tTree, node512)` so downstream proofs never unfold the
512-node concrete table. -/
def ValidTransTable (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI) : Prop :=
  ∀ m : Nat, m ≤ 512 → evalTransNodeDI m = some (lookupTransDI tTree node512 m)

theorem validTransTable_512 : ValidTransTable transNodesTree512 transNode512 := by
  intro m hm
  simpa [lookupTransDI, getTransNodeDI] using evalTransNodeDI_getTransNodeDI m hm

theorem lookupTransDI_sound {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512) {m : Nat} (hm : m ≤ 512) :
    let nd := lookupTransDI tTree node512 m
    nd.cdfI.mem (gaussianCDF ((m : ℝ) / 128)) ∧
    nd.pdfI.mem (gaussianPDFReal 0 1 ((m : ℝ) / 128)) ∧
    nd.expNegI.mem (Real.exp (-((m : ℝ) / 32))) ∧
    nd.expPosI.mem (Real.exp ((m : ℝ) / 32)) := by
  have hev := htab m hm
  unfold evalTransNodeDI at hev
  obtain ⟨cdfI, hcdf, hev1⟩ := Option.bind_eq_some_iff.mp hev
  obtain ⟨pdfI, hpdf, hev2⟩ := Option.bind_eq_some_iff.mp hev1
  obtain ⟨eNegI, heNeg, hev3⟩ := Option.bind_eq_some_iff.mp hev2
  obtain ⟨ePosI, hePos, hev4⟩ := Option.bind_eq_some_iff.mp hev3
  injection hev4 with hnd
  rw [← hnd]
  have hx_v : (⟨m, 128⟩ : URat).valid = true := rfl
  have hz_v : (⟨m, 32⟩ : URat).valid = true := rfl
  have hx : (DInterval.ofURat ⟨m, 128⟩).mem ((m : ℝ) / 128) := by
    simpa [URat.toReal] using DInterval.mem_ofURat hx_v
  have hz : (DInterval.ofURat ⟨m, 32⟩).mem ((m : ℝ) / 32) := by
    simpa [URat.toReal] using DInterval.mem_ofURat hz_v
  exact ⟨mem_gaussCDFNonnegChecked hcdf hx,
    mem_gaussPDFChecked hpdf hx,
    mem_expNeg64Checked heNeg hz,
    mem_expPos64Checked hePos hz⟩

private theorem gaussianPDFReal_anti_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    gaussianPDFReal 0 1 b ≤ gaussianPDFReal 0 1 a := by
  have habs : |-a| ≤ b := by rw [abs_neg, abs_of_nonneg ha]; exact hab
  have h := (gaussianPDFReal_bounds_of_abs_le habs).1
  simpa [gaussianPDFReal, neg_sq] using h

private theorem gaussianCDF_le_one_all (x : ℝ) : gaussianCDF x ≤ 1 := by
  have h := gaussianCDF_neg x
  have h0 := gaussianCDF_nonneg (-x)
  linarith

private theorem gaussianCDF_diff_bounds_nonneg {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    gaussianPDFReal 0 1 c * (b - a) ≤ gaussianCDF b - gaussianCDF a ∧
      gaussianCDF b - gaussianCDF a ≤ gaussianPDFReal 0 1 a * (b - a) := by
  rw [gaussianCDF_sub_eq_integral a b]
  have hc_pdf : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
  have hint_pdf : IntervalIntegrable (gaussianPDFReal 0 1) volume a b :=
    hc_pdf.intervalIntegrable a b
  have hlo := intervalIntegral.integral_mono_on hab (intervalIntegrable_const) hint_pdf
    (fun y hy => (gaussianPDFReal_bounds_of_abs_le (by rw [abs_of_nonneg (ha.trans hy.1)]; exact hy.2.trans hbc)).1)
  have hhi := intervalIntegral.integral_mono_on hab hint_pdf (intervalIntegrable_const)
    (fun y hy => gaussianPDFReal_anti_nonneg ha hy.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)] at hlo hhi
  exact ⟨hlo, hhi⟩

theorem gaussCDFLoFastDI_le {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512) {xLo : SInt} {x : ℝ} (hx : xLo.toReal ≤ x) :
    (gaussCDFLoFastDI tTree node512 xLo).toReal ≤ gaussianCDF x := by
  unfold gaussCDFLoFastDI
  rcases xLo with ⟨neg, mag⟩
  cases neg
  · simp only [Bool.not_false, ↓reduceIte]
    have hxLo_eq : (⟨false, mag⟩ : SInt).toReal = (mag : ℝ) / (2 : ℝ) ^ 60 := sint_false_toReal mag
    by_cases hm512 : Nat.ble 512 (Nat.div mag gridStep128Mag) = true
    · simp only [hm512, ↓reduceIte]
      have hm_ge : 512 ≤ Nat.div mag gridStep128Mag := Nat.le_of_ble_eq_true hm512
      have hmag_ge : 512 * gridStep128Mag ≤ mag :=
        le_trans (Nat.mul_comm _ _ ▸ Nat.mul_le_mul_left gridStep128Mag hm_ge)
          (Nat.mul_div_le mag gridStep128Mag)
      have hx_ge4 : (4 : ℝ) ≤ x := by
        have h4 : (4 : ℝ) ≤ (mag : ℝ) / (2 : ℝ) ^ 60 := by
          rw [le_div_iff₀ (by positivity)]
          have hcast : ((512 * gridStep128Mag : Nat) : ℝ) ≤ (mag : ℝ) := by exact_mod_cast hmag_ge
          unfold gridStep128Mag at hcast; push_cast at hcast; linarith
        linarith [hx, hxLo_eq]
      have hnd512 := (lookupTransDI_sound htab (le_rfl : 512 ≤ 512)).1
      have h512_eq : lookupTransDI tTree node512 512 = node512 := by simp [lookupTransDI]
      rw [h512_eq, show ((512 : Nat) : ℝ) / 128 = 4 by norm_num] at hnd512
      exact hnd512.1.trans (gaussianCDF_mono hx_ge4)
    · have hm512_f : Nat.ble 512 (Nat.div mag gridStep128Mag) = false :=
        Bool.eq_false_iff.mpr hm512
      simp only [hm512_f, Bool.false_eq_true, ↓reduceIte]
      set m := Nat.div mag gridStep128Mag
      have hm_lt : m < 512 := Nat.not_le.mp fun h => hm512 (Nat.ble_eq.mpr h)
      set rem := Nat.mod mag gridStep128Mag
      have hdiv_mod : gridStep128Mag * m + rem = mag := Nat.div_add_mod mag gridStep128Mag
      have hrem_lt : rem < gridStep128Mag := Nat.mod_lt mag (by decide : 0 < gridStep128Mag)
      have hx0_decomp : (mag : ℝ) / (2 : ℝ) ^ 60 = (m : ℝ) / 128 + (rem : ℝ) / (2 : ℝ) ^ 60 := by
        have hcast : (mag : ℝ) = (gridStep128Mag : ℝ) * (m : ℝ) + (rem : ℝ) := by exact_mod_cast hdiv_mod.symm
        rw [hcast]; unfold gridStep128Mag; push_cast; ring
      have hrem_le : (rem : ℝ) / (2 : ℝ) ^ 60 ≤ 1 / 128 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hcast : (rem : ℝ) ≤ (gridStep128Mag : ℝ) := by exact_mod_cast hrem_lt.le
        unfold gridStep128Mag at hcast; push_cast at hcast; linarith
      have hm1_le : Nat.add m 1 ≤ 512 := by change m + 1 ≤ 512; omega
      have hnd0 := lookupTransDI_sound htab (by omega : m ≤ 512)
      have hnd1 := lookupTransDI_sound htab hm1_le
      have hm1_cast : ((Nat.add m 1 : Nat) : ℝ) / 128 = (m : ℝ) / 128 + 1 / 128 := by
        change ((m + 1 : Nat) : ℝ) / 128 = _; push_cast; ring
      have hrem_nn : (0 : ℝ) ≤ (rem : ℝ) / (2 : ℝ) ^ 60 := by positivity
      have hdiff := (gaussianCDF_diff_bounds_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) / 128)
        (by linarith : (m : ℝ) / 128 ≤ (m : ℝ) / 128 + (rem : ℝ) / (2 : ℝ) ^ 60)
        (by linarith [hrem_le, hm1_cast] : (m : ℝ) / 128 + (rem : ℝ) / (2 : ℝ) ^ 60 ≤ ((Nat.add m 1 : Nat) : ℝ) / 128)).1
      have hpdf1_lo : (SInt.maxZero (lookupTransDI tTree node512 (Nat.add m 1)).pdfI.lo).toReal ≤
          gaussianPDFReal 0 1 (((Nat.add m 1 : Nat) : ℝ) / 128) := by
        rw [SInt.toReal_maxZero]
        exact max_le (gaussianPDFReal_nonneg 0 1 _) hnd1.2.1.1
      have hrem_mem : (ptDI ⟨false, rem⟩).mem ((rem : ℝ) / (2 : ℝ) ^ 60) := by
        rw [← sint_false_toReal rem]; exact ptDI_mem_self _
      have hinc := (DInterval.mem_mul
        (ptDI_mem_self (SInt.maxZero (lookupTransDI tTree node512 (Nat.add m 1)).pdfI.lo)) hrem_mem).1
      have hinc_le :
          (DInterval.mul (ptDI (SInt.maxZero (lookupTransDI tTree node512 (Nat.add m 1)).pdfI.lo))
            (ptDI ⟨false, rem⟩)).lo.toReal ≤
            gaussianPDFReal 0 1 (((Nat.add m 1 : Nat) : ℝ) / 128) * ((rem : ℝ) / (2 : ℝ) ^ 60) :=
        hinc.trans (mul_le_mul_of_nonneg_right hpdf1_lo hrem_nn)
      rw [SInt.toReal_add]
      have hcdf_le : gaussianCDF ((m : ℝ) / 128 + (rem : ℝ) / (2 : ℝ) ^ 60) ≤ gaussianCDF x :=
        gaussianCDF_mono (by linarith [hx, hxLo_eq, hx0_decomp])
      linarith [hnd0.1.1, hinc_le, hdiff, hcdf_le]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hz : Nat.beq mag 0 with
    | true =>
      simp only [↓reduceIte]
      have hm0 : mag = 0 := Nat.beq_eq.mp hz
      subst hm0
      have hx0 : 0 ≤ x := by rw [sint_true_toReal] at hx; norm_num at hx; exact hx
      have hhalf := (DInterval.mem_ofURat (q := ⟨1, 2⟩) (by decide)).1
      have hhalf_eq : (⟨1, 2⟩ : URat).toReal = gaussianCDF 0 := by
        rw [gaussianCDF_zero_eq_half]; norm_num [URat.toReal]
      exact (hhalf.trans hhalf_eq.le).trans (gaussianCDF_mono hx0)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hm512 : Nat.ble 512 (Nat.div mag gridStep128Mag) = true
      · simp only [hm512, ↓reduceIte, SInt.toReal_zero]
        exact gaussianCDF_nonneg x
      · have hm512_f : Nat.ble 512 (Nat.div mag gridStep128Mag) = false :=
          Bool.eq_false_iff.mpr hm512
        simp only [hm512_f, Bool.false_eq_true, ↓reduceIte]
        set m := Nat.div mag gridStep128Mag
        have hm_lt : m < 512 := Nat.not_le.mp fun h => hm512 (Nat.ble_eq.mpr h)
        set rem := Nat.mod mag gridStep128Mag
        have hdiv_mod : gridStep128Mag * m + rem = mag := Nat.div_add_mod mag gridStep128Mag
        have hhx : -((mag : ℝ) / (2 : ℝ) ^ 60) ≤ x := by rwa [sint_true_toReal] at hx
        have hx0_decomp : (mag : ℝ) / (2 : ℝ) ^ 60 = (m : ℝ) / 128 + (rem : ℝ) / (2 : ℝ) ^ 60 := by
          have hcast : (mag : ℝ) = (gridStep128Mag : ℝ) * (m : ℝ) + (rem : ℝ) := by exact_mod_cast hdiv_mod.symm
          rw [hcast]; unfold gridStep128Mag; push_cast; ring
        have hnd0 := lookupTransDI_sound htab (by omega : m ≤ 512)
        have hrem_nn : (0 : ℝ) ≤ (rem : ℝ) / (2 : ℝ) ^ 60 := by positivity
        have hdiff := (gaussianCDF_diff_bounds_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) / 128)
          (by linarith : (m : ℝ) / 128 ≤ (m : ℝ) / 128 + (rem : ℝ) / (2 : ℝ) ^ 60)
          le_rfl).2
        have hpdf0_hi : gaussianPDFReal 0 1 ((m : ℝ) / 128) ≤
            (SInt.maxZero (lookupTransDI tTree node512 m).pdfI.hi).toReal := by
          rw [SInt.toReal_maxZero]
          exact hnd0.2.1.2.trans (le_max_right 0 _)
        have hrem_mem : (ptDI ⟨false, rem⟩).mem ((rem : ℝ) / (2 : ℝ) ^ 60) := by
          rw [← sint_false_toReal rem]; exact ptDI_mem_self _
        have hinc := (DInterval.mem_mul
          (ptDI_mem_self (SInt.maxZero (lookupTransDI tTree node512 m).pdfI.hi)) hrem_mem).2
        have hinc_hi :
            gaussianPDFReal 0 1 ((m : ℝ) / 128) * ((rem : ℝ) / (2 : ℝ) ^ 60) ≤
              (DInterval.mul (ptDI (SInt.maxZero (lookupTransDI tTree node512 m).pdfI.hi))
                (ptDI ⟨false, rem⟩)).hi.toReal :=
          (mul_le_mul_of_nonneg_right hpdf0_hi hrem_nn).trans hinc
        set cdfNegHi := SInt.min (DInterval.ofNat 1).hi
          (SInt.add (lookupTransDI tTree node512 m).cdfI.hi
            (DInterval.mul (ptDI (SInt.maxZero (lookupTransDI tTree node512 m).pdfI.hi))
              (ptDI ⟨false, rem⟩)).hi)
        have hcdf_neg_le : gaussianCDF (-x) ≤ cdfNegHi.toReal := by
          have hneg_x_le : -x ≤ (m : ℝ) / 128 + (rem : ℝ) / (2 : ℝ) ^ 60 := by
            linarith [hhx, hx0_decomp]
          have h1 : gaussianCDF (-x) ≤ gaussianCDF ((m : ℝ) / 128 + (rem : ℝ) / (2 : ℝ) ^ 60) :=
            gaussianCDF_mono hneg_x_le
          have hle1 : gaussianCDF (-x) ≤ (DInterval.ofNat 1).hi.toReal :=
            (gaussianCDF_le_one_all (-x)).trans (by simpa using (DInterval.mem_ofNat 1).2)
          dsimp [cdfNegHi]
          rw [SInt.toReal_min, SInt.toReal_add]
          exact le_min hle1 (by linarith [h1, hdiff, hnd0.1.2, hinc_hi])
        have hsub : ((DInterval.ofNat 1).sub (ptDI cdfNegHi)).lo.toReal ≤ 1 - cdfNegHi.toReal := by
          simpa using (DInterval.mem_sub (DInterval.mem_ofNat 1) (ptDI_mem_self cdfNegHi)).1
        have hsym : 1 - gaussianCDF (-x) = gaussianCDF x := by linarith [gaussianCDF_neg x]
        linarith [hsub, hcdf_neg_le, hsym]

theorem mem_gaussPDFAbsFastDI {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512) {absLo absHi : SInt} {x : ℝ}
    (hlo : max 0 absLo.toReal ≤ |x|) (hhi : |x| ≤ max 0 absHi.toReal) :
    (gaussPDFAbsFastDI tTree node512 absLo absHi).mem (gaussianPDFReal 0 1 x) := by
  unfold gaussPDFAbsFastDI
  have hpdf_even : gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 |x| := by
    unfold gaussianPDFReal; simp [sq_abs]
  rw [hpdf_even]
  refine ⟨?_, ?_⟩
  · -- Lower bound on `gaussianPDFReal 0 1 |x|`:
    dsimp only
    by_cases hm512 :
        Nat.ble (Nat.div (Nat.add (SInt.maxZero absHi).mag (Nat.sub gridStep128Mag 1)) gridStep128Mag) 512 = true
    · simp only [hm512, ↓reduceIte]
      set mHiUp := Nat.div (Nat.add (SInt.maxZero absHi).mag (Nat.sub gridStep128Mag 1)) gridStep128Mag
      have hm_le : mHiUp ≤ 512 := Nat.le_of_ble_eq_true hm512
      have hnd := (lookupTransDI_sound htab hm_le).2.1
      have hmag_le : (SInt.maxZero absHi).mag ≤ gridStep128Mag * mHiUp := by
        dsimp [mHiUp]
        change (SInt.maxZero absHi).mag ≤ gridStep128Mag * (((SInt.maxZero absHi).mag + (gridStep128Mag - 1)) / gridStep128Mag)
        have hdiv := Nat.div_add_mod ((SInt.maxZero absHi).mag + (gridStep128Mag - 1)) gridStep128Mag
        have hmod := Nat.mod_lt ((SInt.maxZero absHi).mag + (gridStep128Mag - 1)) (by decide : 0 < gridStep128Mag)
        omega
      have hx_le_m : |x| ≤ (mHiUp : ℝ) / 128 := by
        have hmax_eq := sint_maxZero_mag_toReal absHi
        have hcast : ((SInt.maxZero absHi).mag : ℝ) ≤ (gridStep128Mag : ℝ) * (mHiUp : ℝ) := by exact_mod_cast hmag_le
        have hstep : ((SInt.maxZero absHi).mag : ℝ) / (2 : ℝ) ^ 60 ≤ (mHiUp : ℝ) / 128 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          unfold gridStep128Mag at hcast; push_cast at hcast; linarith
        linarith [hhi, hmax_eq, hstep]
      exact hnd.1.trans (gaussianPDFReal_anti_nonneg (abs_nonneg x) hx_le_m)
    · have hm512_f := Bool.eq_false_iff.mpr hm512
      simp only [hm512_f, Bool.false_eq_true, ↓reduceIte, SInt.toReal_zero]
      exact gaussianPDFReal_nonneg 0 1 |x|
  · -- Upper bound on `gaussianPDFReal 0 1 |x|`:
    dsimp only
    set mLo := Nat.div (SInt.maxZero absLo).mag gridStep128Mag
    by_cases hlt512 : Nat.blt mLo 512 = true
    · have hm_le : mLo ≤ 512 := le_of_lt (Nat.blt_eq.mp hlt512)
      have hnd := (lookupTransDI_sound htab hm_le).2.1
      have hmag_ge : gridStep128Mag * mLo ≤ (SInt.maxZero absLo).mag :=
        Nat.mul_div_le (SInt.maxZero absLo).mag gridStep128Mag
      have hm_le_x : (mLo : ℝ) / 128 ≤ |x| := by
        have hmax_eq := sint_maxZero_mag_toReal absLo
        have hcast : (gridStep128Mag : ℝ) * (mLo : ℝ) ≤ ((SInt.maxZero absLo).mag : ℝ) := by exact_mod_cast hmag_ge
        have hstep : (mLo : ℝ) / 128 ≤ ((SInt.maxZero absLo).mag : ℝ) / (2 : ℝ) ^ 60 := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          unfold gridStep128Mag at hcast; push_cast at hcast; linarith
        linarith [hlo, hmax_eq, hstep]
      exact (gaussianPDFReal_anti_nonneg (by positivity) hm_le_x).trans hnd.2
    · have hlt512_f := Bool.eq_false_iff.mpr hlt512
      have hm_ge : 512 ≤ mLo := Nat.not_lt.mp fun h => hlt512 (Nat.blt_eq.mpr h)
      have hlookup : lookupTransDI tTree node512 mLo = lookupTransDI tTree node512 512 := by
        unfold lookupTransDI; simp [hlt512_f]
      rw [hlookup]
      have hnd512 := (lookupTransDI_sound htab (le_rfl : 512 ≤ 512)).2.1
      have hmag_ge : gridStep128Mag * 512 ≤ (SInt.maxZero absLo).mag :=
        le_trans (Nat.mul_le_mul_left gridStep128Mag hm_ge) (Nat.mul_div_le _ _)
      have h4_le_x : ((512 : Nat) : ℝ) / 128 ≤ |x| := by
        have hmax_eq := sint_maxZero_mag_toReal absLo
        have hcast : (gridStep128Mag : ℝ) * 512 ≤ ((SInt.maxZero absLo).mag : ℝ) := by exact_mod_cast hmag_ge
        have hstep : ((512 : Nat) : ℝ) / 128 ≤ ((SInt.maxZero absLo).mag : ℝ) / (2 : ℝ) ^ 60 := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          unfold gridStep128Mag at hcast; push_cast at hcast ⊢; linarith
        linarith [hlo, hmax_eq, hstep]
      exact (gaussianPDFReal_anti_nonneg (by positivity) h4_le_x).trans hnd512.2

/-! ### Elementary Polynomial Enclosures of `exp(d)`, `exp(-d)`, and `expQuadRemainder` -/

private theorem exp_pos_taylor_bounds {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    1 + d + d ^ 2 / 2 ≤ Real.exp d ∧ Real.exp d ≤ 1 + d + d ^ 2 / 2 + d ^ 3 := by
  constructor
  · have h := Real.sum_le_exp_of_nonneg hd0 3
    norm_num [Finset.sum_range_succ] at h
    linarith
  · have hb := Real.exp_bound (by rw [abs_of_nonneg hd0]; exact hd1) (n := 3) (by decide)
    rw [abs_of_nonneg hd0] at hb
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    have hd3 : 0 ≤ d ^ 3 := by positivity
    linarith [(abs_le.mp hb).2]

private theorem exp_neg_taylor_bounds {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    1 - d + d ^ 2 / 2 - d ^ 3 / 6 ≤ Real.exp (-d) ∧ Real.exp (-d) ≤ 1 - d + d ^ 2 / 2 := by
  have habs_eq : |-d| = d := by rw [abs_neg, abs_of_nonneg hd0]
  have habs : |-d| ≤ 1 := by linarith
  constructor
  · have hb := Real.exp_bound habs (n := 5) (by decide)
    rw [habs_eq] at hb
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    have hlo : 1 - d + d ^ 2 / 2 - d ^ 3 / 6 + d ^ 4 / 24 - d ^ 5 * (1 / 100) ≤ Real.exp (-d) := by
      have h1 := (abs_le.mp hb).1
      ring_nf at h1 ⊢
      linarith
    have hd4 : 0 ≤ d ^ 4 * (1 / 24 - d * (1 / 100)) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith [hlo, hd4]
  · have hb := Real.exp_bound habs (n := 4) (by decide)
    rw [habs_eq] at hb
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    have hhi : Real.exp (-d) ≤ 1 - d + d ^ 2 / 2 - d ^ 3 / 6 + d ^ 4 * (5 / 96) := by
      have h2 := (abs_le.mp hb).2
      ring_nf at h2 ⊢
      linarith
    have hd3 : 0 ≤ d ^ 3 * (1 / 6 - d * (5 / 96)) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith [hhi, hd3]

private theorem expQuadRemainder_eq_div {z : ℝ} (hz : z ≠ 0) :
    expQuadRemainder z = (Real.exp z - 1 - z) / z ^ 2 := by
  have hid := exp_sub_one_sub_eq_sq_mul_expQuadRemainder z
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  rw [eq_div_iff hz2, mul_comm]
  exact hid.symm

private theorem expQuadRemainder_zero : expQuadRemainder 0 = 1 / 2 := by
  unfold expQuadRemainder
  simp only [zero_mul, Real.exp_zero, mul_one]
  have hd : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v - v ^ 2 / 2) (1 - u) u := fun u => by
    have h2 : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u := by
      simpa using ((hasDerivAt_pow 2 u).div_const 2)
    exact (hasDerivAt_id u).sub h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  norm_num

private theorem expQuadRemainder_poly_bound {z : ℝ} (hz : |z| ≤ 1 / 4) :
    |expQuadRemainder z - (1 / 2 + z / 6 + z ^ 2 / 24 + z ^ 3 / 120 + z ^ 4 / 720)| ≤
      |z| ^ 5 / 2520 := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [expQuadRemainder_zero]
    norm_num
  · have hz2_pos : 0 < z ^ 2 := sq_pos_of_ne_zero hz0
    have hb := Real.exp_bound (hz.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)) (n := 7) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    rw [expQuadRemainder_eq_div hz0]
    have hid :
        (Real.exp z - 1 - z) / z ^ 2 - (1 / 2 + z / 6 + z ^ 2 / 24 + z ^ 3 / 120 + z ^ 4 / 720) =
          (Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 + z ^ 6 / 720)) /
            z ^ 2 := by
      field_simp [hz2_pos.ne']; ring
    rw [hid, abs_div, abs_of_pos hz2_pos, div_le_iff₀ hz2_pos]
    have hle : |z| ^ 7 * (1 / 4410) ≤ |z| ^ 5 / 2520 * z ^ 2 := by
      rw [← sq_abs]
      have h52 : |z| ^ 5 * |z| ^ 2 = |z| ^ 7 := by ring
      have hp7 : 0 ≤ |z| ^ 7 := by positivity
      linarith
    exact hb.trans hle

theorem expNegHiFastDI_sound {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512) {uLo : SInt} {u : ℝ}
    (hu : max 0 uLo.toReal ≤ u) :
    Real.exp (-u) ≤ (expNegHiFastDI tTree node512 uLo).toReal := by
  unfold expNegHiFastDI
  have hu0_eq : ((SInt.maxZero uLo).mag : ℝ) / (2 : ℝ) ^ 60 = (SInt.maxZero uLo).toReal := by
    rw [sint_maxZero_mag_toReal, SInt.toReal_maxZero]
  have hu0_le : (SInt.maxZero uLo).toReal ≤ u := by rwa [SInt.toReal_maxZero]
  by_cases hm512 : Nat.ble 512 (Nat.div (SInt.maxZero uLo).mag gridStep32Mag) = true
  · simp only [hm512, ↓reduceIte]
    have hm_ge : 512 ≤ Nat.div (SInt.maxZero uLo).mag gridStep32Mag := Nat.le_of_ble_eq_true hm512
    have hmag_ge : 512 * gridStep32Mag ≤ (SInt.maxZero uLo).mag :=
      le_trans (Nat.mul_comm _ _ ▸ Nat.mul_le_mul_left gridStep32Mag hm_ge)
        (Nat.mul_div_le _ gridStep32Mag)
    have hu_ge16 : (16 : ℝ) ≤ u := by
      have h16 : (16 : ℝ) ≤ ((SInt.maxZero uLo).mag : ℝ) / (2 : ℝ) ^ 60 := by
        rw [le_div_iff₀ (by positivity)]
        have hcast : ((512 * gridStep32Mag : Nat) : ℝ) ≤ ((SInt.maxZero uLo).mag : ℝ) := by exact_mod_cast hmag_ge
        unfold gridStep32Mag at hcast; push_cast at hcast; linarith
      linarith [hu0_le, hu0_eq]
    have hnd512 := (lookupTransDI_sound htab (le_rfl : 512 ≤ 512)).2.2.1
    have h512_eq : lookupTransDI tTree node512 512 = node512 := by simp [lookupTransDI]
    rw [h512_eq, show ((512 : Nat) : ℝ) / 32 = 16 by norm_num] at hnd512
    exact (Real.exp_le_exp.mpr (by linarith)).trans hnd512.2
  · have hm512_f := Bool.eq_false_iff.mpr hm512
    simp only [hm512_f, Bool.false_eq_true, ↓reduceIte]
    set m := Nat.div (SInt.maxZero uLo).mag gridStep32Mag
    have hm_lt : m < 512 := Nat.not_le.mp fun h => hm512 (Nat.ble_eq.mpr h)
    set rem := Nat.mod (SInt.maxZero uLo).mag gridStep32Mag
    have hdiv_mod : gridStep32Mag * m + rem = (SInt.maxZero uLo).mag :=
      Nat.div_add_mod _ gridStep32Mag
    have hrem_lt : rem < gridStep32Mag := Nat.mod_lt _ (by decide : 0 < gridStep32Mag)
    set d : ℝ := (rem : ℝ) / (2 : ℝ) ^ 60
    have hd0 : 0 ≤ d := by positivity
    have hd_le : d ≤ 1 / 32 := by
      dsimp [d]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hcast : (rem : ℝ) ≤ (gridStep32Mag : ℝ) := by exact_mod_cast hrem_lt.le
      unfold gridStep32Mag at hcast; push_cast at hcast; linarith
    have hu0_decomp : (SInt.maxZero uLo).toReal = (m : ℝ) / 32 + d := by
      rw [← hu0_eq]
      have hcast : ((SInt.maxZero uLo).mag : ℝ) = (gridStep32Mag : ℝ) * (m : ℝ) + (rem : ℝ) := by
        exact_mod_cast hdiv_mod.symm
      rw [hcast]; dsimp [d]; unfold gridStep32Mag; push_cast; ring
    have hd_mem : (ptDI ⟨false, rem⟩).mem d := by
      dsimp [d]; rw [← sint_false_toReal rem]; exact ptDI_mem_self _
    have hfac_mem :
        (DInterval.add (DInterval.sub (DInterval.ofNat 1) (ptDI ⟨false, rem⟩))
          (DInterval.divNat (DInterval.sq (ptDI ⟨false, rem⟩)) 2)).mem (1 - d + d ^ 2 / 2) := by
      have hsq := DInterval.mem_divNat (DInterval.mem_sq hd_mem) (by decide : 1 ≤ 2)
      have h1 := DInterval.mem_sub (DInterval.mem_ofNat 1) hd_mem
      simpa using DInterval.mem_add h1 hsq
    have hnd := (lookupTransDI_sound htab (by omega : m ≤ 512)).2.2.1
    have hprod_mem := DInterval.mem_mul hnd hfac_mem
    have hexp_u0 : Real.exp (-(SInt.maxZero uLo).toReal) ≤
        Real.exp (-((m : ℝ) / 32)) * (1 - d + d ^ 2 / 2) := by
      rw [hu0_decomp, neg_add, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (exp_neg_taylor_bounds hd0 (hd_le.trans (by norm_num))).2
        (Real.exp_nonneg _)
    exact (Real.exp_le_exp.mpr (neg_le_neg hu0_le)).trans (hexp_u0.trans hprod_mem.2)

theorem mem_expNonnegIvalFastDI {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512) {uI out : DInterval} {u : ℝ}
    (h : expNonnegIvalFastDI tTree node512 uI = some out) (hu : uI.mem u) :
    out.mem (Real.exp u) := by
  unfold expNonnegIvalFastDI at h
  obtain ⟨hg, h⟩ := guard_cond_eq_some h
  simp only [forceHighDI_eq, Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨hnn, hhi_nneg⟩, hhi_lt⟩
  have hlo0 : 0 ≤ uI.lo.toReal := (DInterval.nonnegGuard_iff uI).mp hnn
  have hlo_eq : uI.lo.toReal = (uI.lo.mag : ℝ) / (2 : ℝ) ^ 60 := sint_toReal_eq_mag_of_nonneg hlo0
  have hhi_eq : uI.hi.toReal = (uI.hi.mag : ℝ) / (2 : ℝ) ^ 60 := sint_toReal_of_neg_false hhi_nneg
  have hhi_lt_nat : uI.hi.mag < 512 * gridStep32Mag := Nat.blt_eq.mp hhi_lt
  set mLo := Nat.div uI.lo.mag gridStep32Mag
  set rLo := Nat.mod uI.lo.mag gridStep32Mag
  set mHi := Nat.div uI.hi.mag gridStep32Mag
  set rHi := Nat.mod uI.hi.mag gridStep32Mag
  have hmHi_lt : mHi < 512 := by
    dsimp [mHi]
    have hdiv := Nat.div_add_mod uI.hi.mag gridStep32Mag
    change uI.hi.mag / gridStep32Mag < 512
    unfold gridStep32Mag at hhi_lt_nat hdiv ⊢; omega
  have hmLo_le : mLo ≤ 512 := by
    have hle_mag : uI.lo.mag ≤ uI.hi.mag := by
      have hreal : (uI.lo.mag : ℝ) / (2 : ℝ) ^ 60 ≤ (uI.hi.mag : ℝ) / (2 : ℝ) ^ 60 := by
        linarith [hu.1, hu.2, hlo_eq, hhi_eq]
      have h1 : (uI.lo.mag : ℝ) ≤ (uI.hi.mag : ℝ) :=
        (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ 60)).mp hreal
      exact_mod_cast h1
    have : mLo ≤ mHi := Nat.div_le_div_right hle_mag
    omega
  refine ⟨?_, ?_⟩
  · set dLo : ℝ := (rLo : ℝ) / (2 : ℝ) ^ 60
    have hdLo0 : 0 ≤ dLo := by positivity
    have hrLo_lt : rLo < gridStep32Mag := Nat.mod_lt _ (by decide : 0 < gridStep32Mag)
    have hdLo1 : dLo ≤ 1 := by
      dsimp [dLo]; rw [div_le_one (by positivity)]
      have hc : (rLo : ℝ) ≤ (gridStep32Mag : ℝ) := by exact_mod_cast hrLo_lt.le
      unfold gridStep32Mag at hc; push_cast at hc; linarith
    have hdiv_lo : gridStep32Mag * mLo + rLo = uI.lo.mag := Nat.div_add_mod _ _
    have hlo_decomp : uI.lo.toReal = (mLo : ℝ) / 32 + dLo := by
      rw [hlo_eq]
      have hc : (uI.lo.mag : ℝ) = (gridStep32Mag : ℝ) * (mLo : ℝ) + (rLo : ℝ) := by exact_mod_cast hdiv_lo.symm
      rw [hc]; dsimp [dLo]; unfold gridStep32Mag; push_cast; ring
    have hd_mem : (ptDI ⟨false, rLo⟩).mem dLo := by dsimp [dLo]; rw [← sint_false_toReal]; exact ptDI_mem_self _
    have hfac_mem :
        (DInterval.add (DInterval.add (DInterval.ofNat 1) (ptDI ⟨false, rLo⟩))
          (DInterval.divNat (DInterval.sq (ptDI ⟨false, rLo⟩)) 2)).mem (1 + dLo + dLo ^ 2 / 2) := by
      have hsq := DInterval.mem_divNat (DInterval.mem_sq hd_mem) (by decide : 1 ≤ 2)
      simpa using DInterval.mem_add (DInterval.mem_add (DInterval.mem_ofNat 1) hd_mem) hsq
    have hnd := (lookupTransDI_sound htab hmLo_le).2.2.2
    have hprod := (DInterval.mem_mul hnd hfac_mem).1
    have hexp_lo : Real.exp ((mLo : ℝ) / 32) * (1 + dLo + dLo ^ 2 / 2) ≤ Real.exp uI.lo.toReal := by
      rw [hlo_decomp, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (exp_pos_taylor_bounds hdLo0 hdLo1).1 (Real.exp_nonneg _)
    exact hprod.trans (hexp_lo.trans (Real.exp_le_exp.mpr hu.1))
  · set dHi : ℝ := (rHi : ℝ) / (2 : ℝ) ^ 60
    have hdHi0 : 0 ≤ dHi := by positivity
    have hrHi_lt : rHi < gridStep32Mag := Nat.mod_lt _ (by decide : 0 < gridStep32Mag)
    have hdHi1 : dHi ≤ 1 := by
      dsimp [dHi]; rw [div_le_one (by positivity)]
      have hc : (rHi : ℝ) ≤ (gridStep32Mag : ℝ) := by exact_mod_cast hrHi_lt.le
      unfold gridStep32Mag at hc; push_cast at hc; linarith
    have hdiv_hi : gridStep32Mag * mHi + rHi = uI.hi.mag := Nat.div_add_mod _ _
    have hhi_decomp : uI.hi.toReal = (mHi : ℝ) / 32 + dHi := by
      rw [hhi_eq]
      have hc : (uI.hi.mag : ℝ) = (gridStep32Mag : ℝ) * (mHi : ℝ) + (rHi : ℝ) := by exact_mod_cast hdiv_hi.symm
      rw [hc]; dsimp [dHi]; unfold gridStep32Mag; push_cast; ring
    have hd_mem : (ptDI ⟨false, rHi⟩).mem dHi := by dsimp [dHi]; rw [← sint_false_toReal]; exact ptDI_mem_self _
    have hd2_mem := DInterval.mem_sq hd_mem
    have hd3_mem : (DInterval.mul (DInterval.sq (ptDI ⟨false, rHi⟩)) (ptDI ⟨false, rHi⟩)).mem (dHi ^ 3) := by
      simpa [pow_succ, pow_two] using DInterval.mem_mul hd2_mem hd_mem
    have hfac_mem :
        (DInterval.add
          (DInterval.add (DInterval.add (DInterval.ofNat 1) (ptDI ⟨false, rHi⟩))
            (DInterval.divNat (DInterval.sq (ptDI ⟨false, rHi⟩)) 2))
          (DInterval.mul (DInterval.sq (ptDI ⟨false, rHi⟩)) (ptDI ⟨false, rHi⟩))).mem
          (1 + dHi + dHi ^ 2 / 2 + dHi ^ 3) := by
      have hsq := DInterval.mem_divNat hd2_mem (by decide : 1 ≤ 2)
      simpa using DInterval.mem_add (DInterval.mem_add (DInterval.mem_add (DInterval.mem_ofNat 1) hd_mem) hsq) hd3_mem
    have hnd := (lookupTransDI_sound htab (by omega : mHi ≤ 512)).2.2.2
    have hprod := (DInterval.mem_mul hnd hfac_mem).2
    have hexp_hi : Real.exp uI.hi.toReal ≤ Real.exp ((mHi : ℝ) / 32) * (1 + dHi + dHi ^ 2 / 2 + dHi ^ 3) := by
      rw [hhi_decomp, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (exp_pos_taylor_bounds hdHi0 hdHi1).2 (Real.exp_nonneg _)
    exact (Real.exp_le_exp.mpr hu.2).trans (hexp_hi.trans hprod)

theorem mem_expNegIvalFastDI {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512) {uI out : DInterval} {u : ℝ}
    (h : expNegIvalFastDI tTree node512 uI = some out) (hu : uI.mem u) :
    out.mem (Real.exp (-u)) := by
  unfold expNegIvalFastDI at h
  obtain ⟨hg, h⟩ := guard_cond_eq_some h
  rw [Bool.and_eq_true] at hg
  rcases hg with ⟨hnn, hhi_nneg⟩
  have hlo0 : 0 ≤ uI.lo.toReal := (DInterval.nonnegGuard_iff uI).mp hnn
  have hhi_ub : Real.exp (-u) ≤ (expNegHiFastDI tTree node512 uI.lo).toReal :=
    expNegHiFastDI_sound htab (max_le (hlo0.trans hu.1) hu.1)
  dsimp only at h
  by_cases hm512 : Nat.ble 512 (Nat.div uI.hi.mag gridStep32Mag) = true
  · simp only [hm512, ↓reduceIte, forceHighDI_eq, Option.some.injEq] at h
    subst h
    exact ⟨by rw [SInt.toReal_zero]; exact Real.exp_nonneg _, hhi_ub⟩
  · have hm512_f := Bool.eq_false_iff.mpr hm512
    simp only [hm512_f, Bool.false_eq_true, ↓reduceIte, forceHighDI_eq, Option.some.injEq] at h
    subst h
    refine ⟨?_, hhi_ub⟩
    rw [SInt.toReal_maxZero]
    refine max_le (Real.exp_nonneg _) ?_
    set mHi := Nat.div uI.hi.mag gridStep32Mag
    have hm_lt : mHi < 512 := Nat.not_le.mp fun hle => hm512 (Nat.ble_eq.mpr hle)
    have hhi_eq : uI.hi.toReal = (uI.hi.mag : ℝ) / (2 : ℝ) ^ 60 := sint_toReal_of_neg_false hhi_nneg
    set rHi := Nat.mod uI.hi.mag gridStep32Mag
    set dHi : ℝ := (rHi : ℝ) / (2 : ℝ) ^ 60
    have hdHi0 : 0 ≤ dHi := by positivity
    have hrHi_lt : rHi < gridStep32Mag := Nat.mod_lt _ (by decide : 0 < gridStep32Mag)
    have hdHi1 : dHi ≤ 1 := by
      dsimp [dHi]; rw [div_le_one (by positivity)]
      have hc : (rHi : ℝ) ≤ (gridStep32Mag : ℝ) := by exact_mod_cast hrHi_lt.le
      unfold gridStep32Mag at hc; push_cast at hc; linarith
    have hdiv_hi : gridStep32Mag * mHi + rHi = uI.hi.mag := Nat.div_add_mod _ _
    have hhi_decomp : uI.hi.toReal = (mHi : ℝ) / 32 + dHi := by
      rw [hhi_eq]
      have hc : (uI.hi.mag : ℝ) = (gridStep32Mag : ℝ) * (mHi : ℝ) + (rHi : ℝ) := by exact_mod_cast hdiv_hi.symm
      rw [hc]; dsimp [dHi]; unfold gridStep32Mag; push_cast; ring
    have hd_mem : (ptDI ⟨false, rHi⟩).mem dHi := by dsimp [dHi]; rw [← sint_false_toReal]; exact ptDI_mem_self _
    have hd2_mem := DInterval.mem_sq hd_mem
    have hd3_mem : (DInterval.mul (DInterval.sq (ptDI ⟨false, rHi⟩)) (ptDI ⟨false, rHi⟩)).mem (dHi ^ 3) := by
      simpa [pow_succ, pow_two] using DInterval.mem_mul hd2_mem hd_mem
    have hfac_mem :
        (DInterval.sub
          (DInterval.add (DInterval.sub (DInterval.ofNat 1) (ptDI ⟨false, rHi⟩))
            (DInterval.divNat (DInterval.sq (ptDI ⟨false, rHi⟩)) 2))
          (DInterval.divNat (DInterval.mul (DInterval.sq (ptDI ⟨false, rHi⟩)) (ptDI ⟨false, rHi⟩)) 6)).mem
          (1 - dHi + dHi ^ 2 / 2 - dHi ^ 3 / 6) := by
      have hsq := DInterval.mem_divNat hd2_mem (by decide : 1 ≤ 2)
      have hcb := DInterval.mem_divNat hd3_mem (by decide : 1 ≤ 6)
      simpa using DInterval.mem_sub (DInterval.mem_add (DInterval.mem_sub (DInterval.mem_ofNat 1) hd_mem) hsq) hcb
    have hfac_mz := mem_diMaxZero5To9 hfac_mem
    have hnd := (lookupTransDI_sound htab (by omega : mHi ≤ 512)).2.2.1
    have hprod := (DInterval.mem_mul hnd hfac_mz).1
    have hmax_le_exp : max 0 (1 - dHi + dHi ^ 2 / 2 - dHi ^ 3 / 6) ≤ Real.exp (-dHi) :=
      max_le (Real.exp_nonneg _) (exp_neg_taylor_bounds hdHi0 hdHi1).1
    have hexp_hi :
        Real.exp (-((mHi : ℝ) / 32)) * max 0 (1 - dHi + dHi ^ 2 / 2 - dHi ^ 3 / 6) ≤
          Real.exp (-uI.hi.toReal) := by
      rw [hhi_decomp, neg_add, Real.exp_add]
      exact mul_le_mul_of_nonneg_left hmax_le_exp (Real.exp_nonneg _)
    exact hprod.trans (hexp_hi.trans (Real.exp_le_exp.mpr (neg_le_neg hu.2)))

theorem mem_expSignedPtFastDI {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512) {s : SInt} {out : DInterval}
    (h : expSignedPtFastDI tTree node512 s = some out) :
    out.mem (Real.exp s.toReal) := by
  unfold expSignedPtFastDI at h
  rcases s with ⟨ng, mg⟩
  cases ng
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact mem_expNonnegIvalFastDI htab h (ptDI_mem_self _)
  · simp only [↓reduceIte] at h
    have hneg_eq : (⟨true, mg⟩ : SInt).toReal = -(⟨false, mg⟩ : SInt).toReal := by
      rw [sint_true_toReal, sint_false_toReal]
    rw [hneg_eq]
    exact mem_expNegIvalFastDI htab h (ptDI_mem_self _)

theorem mem_expQuadRemPtFastDI {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512) {s : SInt} {out : DInterval}
    (h : expQuadRemPtFastDI tTree node512 s = some out) :
    out.mem (expQuadRemainder s.toReal) := by
  unfold expQuadRemPtFastDI at h
  set z : ℝ := s.toReal
  have hpsi_nn : 0 ≤ expQuadRemainder z := expQuadRemainder_nonneg z
  by_cases hqtr : Nat.blt s.mag oneQuarterMag5To9 = true
  · simp only [hqtr, ↓reduceIte, forceHighDI_eq, Option.some.injEq] at h
    subst h
    have hlt_qtr : s.mag < oneQuarterMag5To9 := Nat.blt_eq.mp hqtr
    have hz_abs_le : |z| ≤ 1 / 4 := by
      rw [← sint_toReal_abs_eq s, sint_false_toReal]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hc : (s.mag : ℝ) ≤ (oneQuarterMag5To9 : ℝ) := by exact_mod_cast hlt_qtr.le
      unfold oneQuarterMag5To9 at hc; push_cast at hc; linarith
    have hz_mem : (ptDI s).mem z := ptDI_mem_self s
    have hz2 := DInterval.mem_sq hz_mem
    have hz3 : (DInterval.mul (DInterval.sq (ptDI s)) (ptDI s)).mem (z ^ 3) := by
      simpa [pow_succ, pow_two] using DInterval.mem_mul hz2 hz_mem
    have hz4 : (DInterval.sq (DInterval.sq (ptDI s))).mem (z ^ 4) := by
      simpa [show (z ^ 2) ^ 2 = z ^ 4 by ring] using DInterval.mem_sq hz2
    have hhalf_v : (⟨1, 2⟩ : URat).valid = true := by decide
    have hhalf : (DInterval.ofURat ⟨1, 2⟩).mem (1 / 2 : ℝ) := by
      simpa [URat.toReal] using DInterval.mem_ofURat hhalf_v
    set polyI := DInterval.add
      (DInterval.add (DInterval.add (DInterval.ofURat ⟨1, 2⟩) (DInterval.divNat (ptDI s) 6))
        (DInterval.divNat (DInterval.sq (ptDI s)) 24))
      (DInterval.add (DInterval.divNat (DInterval.mul (DInterval.sq (ptDI s)) (ptDI s)) 120)
        (DInterval.divNat (DInterval.sq (DInterval.sq (ptDI s))) 720))
    have hpoly_mem : polyI.mem (1 / 2 + z / 6 + z ^ 2 / 24 + z ^ 3 / 120 + z ^ 4 / 720) := by
      have t1 := DInterval.mem_divNat hz_mem (by decide : 1 ≤ 6)
      have t2 := DInterval.mem_divNat hz2 (by decide : 1 ≤ 24)
      have t3 := DInterval.mem_divNat hz3 (by decide : 1 ≤ 120)
      have t4 := DInterval.mem_divNat hz4 (by decide : 1 ≤ 720)
      have s1 := DInterval.mem_add (DInterval.mem_add hhalf t1) t2
      have s2 := DInterval.mem_add t3 t4
      have stot := DInterval.mem_add s1 s2
      simpa [polyI, add_assoc] using stot
    have hz_abs_mem : (ptDI ⟨false, s.mag⟩).mem |z| := by
      rw [← sint_toReal_abs_eq s]; exact ptDI_mem_self _
    have herr_ub := (DInterval.mem_divNat (DInterval.mem_pow hz_abs_mem 5) (by decide : 1 ≤ 2520)).2
    have hrem_bd := expQuadRemainder_poly_bound hz_abs_le
    set errHi := (DInterval.divNat (DInterval.pow (ptDI ⟨false, s.mag⟩) 5) 2520).hi
    have herr_mem : (⟨SInt.negate errHi, errHi⟩ : DInterval).mem
        (expQuadRemainder z - (1 / 2 + z / 6 + z ^ 2 / 24 + z ^ 3 / 120 + z ^ 4 / 720)) := by
      rw [DInterval.mem, SInt.toReal_negate]
      exact abs_le.mp (hrem_bd.trans (by simpa using herr_ub))
    have hsum := DInterval.mem_add hpoly_mem herr_mem
    have hsum' : (DInterval.add polyI ⟨SInt.negate errHi, errHi⟩).mem (expQuadRemainder z) := by
      have hring :
          1 / 2 + z / 6 + z ^ 2 / 24 + z ^ 3 / 120 + z ^ 4 / 720 +
            (expQuadRemainder z - (1 / 2 + z / 6 + z ^ 2 / 24 + z ^ 3 / 120 + z ^ 4 / 720)) =
          expQuadRemainder z := by ring
      rwa [hring] at hsum
    have hmz := mem_diMaxZero5To9 hsum'
    rwa [max_eq_right hpsi_nn] at hmz
  · have hqtr_f := Bool.eq_false_iff.mpr hqtr
    simp only [hqtr_f, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨eI, heI, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hz2_pos, hrest'⟩ := guard_cond_eq_some hrest
    simp only [forceHighDI_eq, Option.some.injEq] at hrest'
    subst hrest'
    have hz_ne0 : z ≠ 0 := by
      intro h0
      have hpos := (DInterval.posGuard_iff _).mp hz2_pos
      have hm := (DInterval.mem_sq (ptDI_mem_self s)).1
      dsimp [z] at h0; rw [h0] at hm; norm_num at hm; linarith
    have he_mem := mem_expSignedPtFastDI htab heI
    have hnum_mem := DInterval.mem_sub (DInterval.mem_sub he_mem (DInterval.mem_ofNat 1)) (ptDI_mem_self s)
    have hdiv_mem := mem_divIccPosDI hz2_pos hnum_mem (DInterval.mem_sq (ptDI_mem_self s))
    have hpsi_eq := (expQuadRemainder_eq_div hz_ne0).symm
    have hdiv' : (divIccPosDI ((eI.sub (DInterval.ofNat 1)).sub (ptDI s)) (ptDI s).sq).mem
        (expQuadRemainder z) := by
      simpa [z, hpsi_eq] using hdiv_mem
    have hmz := mem_diMaxZero5To9 hdiv'
    rwa [max_eq_right hpsi_nn] at hmz

theorem mem_expQuadRemIvalFastDI {tTree : TransBinTree TransNodeDI} {node512 : TransNodeDI}
    (htab : ValidTransTable tTree node512) {zI out : DInterval} {z : ℝ}
    (h : expQuadRemIvalFastDI tTree node512 zI = some out) (hz : zI.mem z) :
    out.mem (expQuadRemainder z) := by
  unfold expQuadRemIvalFastDI at h
  obtain ⟨loI, hlo, h1⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hiI, hhi, h2⟩ := Option.bind_eq_some_iff.mp h1
  simp only [forceHighDI_eq, Option.some.injEq] at h2
  subst h2
  have hlo_mem := mem_expQuadRemPtFastDI htab hlo
  have hhi_mem := mem_expQuadRemPtFastDI htab hhi
  exact ⟨hlo_mem.1.trans (expQuadRemainder_mono hz.1),
         (expQuadRemainder_mono hz.2).trans hhi_mem.2⟩

end BerryEsseen

end
