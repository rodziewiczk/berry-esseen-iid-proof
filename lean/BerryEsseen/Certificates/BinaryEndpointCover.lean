module

public import BerryEsseen.Certificates.BinaryEndpointCell
public import BerryEsseen.Certificates.BinaryMassGrid
public import BerryEsseen.Certificates.BinarySqrtGrid

/-! # Adaptive dyadic covers of all Bernoulli parameters

For each count, start with [0,1]. Stop if the integer comparison succeeds
throughout the interval. Otherwise split at the midpoint and check both
children. Exhausting the depth allowance signals failure. -/

@[expose] public section
open Set
namespace BerryEsseen.BinaryGrid

def cellCheckAt (target n k a d : ℕ) : Bool :=
  let b := a+1
  let f := binaryCdfGridUpper n a d (k+1)
  let hi := sqrtHi n a b d
  let den := denomLo a b d
  withinBudgetAt target d hi f 0 den ||
    withinBudgetAt target d hi f (gaussianTicks ((k:ℤ)*d-(n:ℤ)*b) (sqrtLo n a b d) hi) den

def coverCheckAt (target n k : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, d => cellCheckAt target n k a d
  | t+1, a, d => cellCheckAt target n k a d ||
      (coverCheckAt target n k t (2*a) (2*d) && coverCheckAt target n k t (2*a+1) (2*d))

/-- Twenty bisections suffice in the range certified here. -/
def rowCheckAt (target n : ℕ) : Bool := (List.range (n+1)).all (fun k => coverCheckAt target n k 20 0 1)

theorem cellCheckAt_sound {target n k a d : ℕ} (hn : 0 < n) (hk : k ≤ n) (had : a < d)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hl : (a:ℝ) ≤ d*p) (hu : (d:ℝ)*p ≤ (a+1:ℕ))
    (h : cellCheckAt target n k a d = true) : binaryRightScore p n k ≤ (target:ℝ)/10000 := by
  have hd : 0 < d := by omega
  have hs := sqrtGrid_sound (n:=n) (Nat.le_succ a) had hp hl hu
  have hf := binaryCdfGridUpper_sound hk hd had.le ⟨hp.1.le,hp.2.le⟩ hl
  have hw := denomLo_sound had hl hu
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact withinBudgetAt_sound hd hp hs.2 hf
      (by simpa only [Nat.cast_zero,zero_div] using gaussianCDF_nonneg (bernoulliSumAtom p n k)) hw h
  · exact withinBudgetAt_sound hd hp hs.2 hf (gaussianTicks_sound hd hn hp hu hs) hw h

theorem coverCheckAt_sound {target n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {p : ℝ}
    (hp : p ∈ Ioo (0:ℝ) 1) (t a d : ℕ) (had : a < d)
    (hl : (a:ℝ) ≤ d*p) (hu : (d:ℝ)*p ≤ (a+1:ℕ))
    (h : coverCheckAt target n k t a d = true) : binaryRightScore p n k ≤ (target:ℝ)/10000 := by
  induction t generalizing a d with
  | zero => exact cellCheckAt_sound hn hk had hp hl hu h
  | succ t ih =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact cellCheckAt_sound hn hk had hp hl hu h
    · rcases Bool.and_eq_true_iff.mp h with ⟨hleft,hright⟩
      push_cast at hu
      rcases le_total ((2:ℝ)*d*p) (2*a+1) with h | h
      · exact ih (2*a) (2*d) (by omega) (by push_cast; linarith only [hl])
          (by push_cast; linarith only [h]) hleft
      · exact ih (2*a+1) (2*d) (by omega) (by push_cast; linarith only [h])
          (by push_cast; linarith only [hu]) hright

theorem rowCheckAt_sound (target n : ℕ) (hn : 0 < n) (h : rowCheckAt target n = true)
    (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    normalizedScore (standardizedBernoulli p hp) n ≤ (target:ℝ)/10000 := by
  apply (uniform_binary_bound_iff_positive_endpoints n hn _).mpr _ p hp
  intro q hq k hk
  have ht := List.all_eq_true.mp h k (List.mem_range.mpr (by omega : k < n+1))
  exact coverCheckAt_sound hn hk hq 20 0 1 (by decide)
    (by simpa only [Nat.cast_zero,Nat.cast_one,one_mul] using hq.1.le)
    (by simpa only [zero_add,Nat.cast_one,one_mul] using hq.2.le) ht


abbrev cellCheck (n k a d : ℕ) : Bool := cellCheckAt 4097 n k a d
abbrev coverCheck (n k t a d : ℕ) : Bool := coverCheckAt 4097 n k t a d
abbrev rowCheck (n : ℕ) : Bool := rowCheckAt 4097 n

theorem cellCheck_sound {n k a d : ℕ} (hn : 0 < n) (hk : k ≤ n) (had : a < d)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hl : (a:ℝ) ≤ d*p) (hu : (d:ℝ)*p ≤ (a+1:ℕ))
    (h : cellCheck n k a d = true) : binaryRightScore p n k ≤ 4097/10000 :=
  cellCheckAt_sound hn hk had hp hl hu h

theorem coverCheck_sound {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {p : ℝ}
    (hp : p ∈ Ioo (0:ℝ) 1) (t a d : ℕ) (had : a < d)
    (hl : (a:ℝ) ≤ d*p) (hu : (d:ℝ)*p ≤ (a+1:ℕ))
    (h : coverCheck n k t a d = true) : binaryRightScore p n k ≤ 4097/10000 :=
  coverCheckAt_sound hn hk hp t a d had hl hu h

theorem rowCheck_sound (n : ℕ) (hn : 0 < n) (h : rowCheck n = true)
    (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    normalizedScore (standardizedBernoulli p hp) n ≤ 4097/10000 :=
  rowCheckAt_sound 4097 n hn h p hp

private theorem withinBudgetAt_mono {s t d hi f g den : ℕ} (hst : s ≤ t)
    (h : withinBudgetAt s d hi f g den = true) : withinBudgetAt t d hi f g den = true :=
  decide_eq_true ((of_decide_eq_true h).trans (Nat.mul_le_mul_right den (Nat.mul_le_mul_right (unit^2) hst)))

private theorem cellCheckAt_mono {s t n k a d : ℕ} (hst : s ≤ t) (h : cellCheckAt s n k a d = true) :
    cellCheckAt t n k a d = true := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Bool.or_eq_true_iff.mpr (Or.inl (withinBudgetAt_mono hst h))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (withinBudgetAt_mono hst h))

private theorem coverCheckAt_mono {s t n k : ℕ} (hst : s ≤ t) (depth a d : ℕ)
    (h : coverCheckAt s n k depth a d = true) : coverCheckAt t n k depth a d = true := by
  induction depth generalizing a d with
  | zero => exact cellCheckAt_mono hst h
  | succ dep ih =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact Bool.or_eq_true_iff.mpr (Or.inl (cellCheckAt_mono hst h))
    · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨ih _ _ hl,ih _ _ hr⟩))

/-- A verified dyadic cover remains valid after increasing the score budget. -/
theorem rowCheckAt_mono {s t n : ℕ} (hst : s ≤ t) (h : rowCheckAt s n = true) : rowCheckAt t n = true := by
  apply List.all_eq_true.mpr
  intro k hk
  exact coverCheckAt_mono hst 20 0 1 (List.all_eq_true.mp h k hk)

end BerryEsseen.BinaryGrid
