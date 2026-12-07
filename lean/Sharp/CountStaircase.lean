module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Lean.Elab.Tactic.Omega

/-!
# Deterministic count coupling

Adapted from Berry-Esseen_Lean, revision 7be87bb, Analysis/CountStaircase.lean.
Only the definition of the incoming floor reward is needed from QuarticMajorant.

This is the pathwise finite-count argument in manuscript Lemma `dc:coupling`.
The successful closed-threshold events of a positively spaced sequence are an
initial interval. Missing the reference count loses at least its weight;
otherwise the number of incoming counts is bounded by the incoming floor.

No probability or independence assertion is made in this file. Indices outside
`0, ..., n` never contribute, and equality at a threshold is a success.
-/

@[expose] public section

noncomputable section

open Finset

namespace Sharp

def incomingFloorReward (c R z : ℝ) : ℝ := R * max 0 (Int.floor (-z / c) : ℝ)

/-- Weighted change from the reference initial interval of legal counts. -/
def countDiscrepancy (n k : ℕ) (w Z : ℕ → ℝ) (H : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), w j *
    ((if Z j ≤ H then (1 : ℝ) else 0) - (if j ≤ k then (1 : ℝ) else 0))

/-- Positive successor gaps telescope to the all-pair spacing used below. -/
theorem countSpacing_of_successor (n : ℕ) (Z : ℕ → ℝ) (c : ℝ)
    (hstep : ∀ j, j < n → c ≤ Z (j + 1) - Z j) :
    ∀ i j, i ≤ j → j ≤ n → c * ((j : ℝ) - (i : ℝ)) ≤ Z j - Z i := by
  intro i j
  induction j generalizing i with
  | zero =>
      intro hij _
      have hi : i = 0 := Nat.eq_zero_of_le_zero hij
      subst i
      simp
  | succ j ih =>
      intro hij hjn
      by_cases heq : i = j + 1
      · subst i
        simp
      · have hij' : i ≤ j := by omega
        have hjn' : j ≤ n := by omega
        have hjlt : j < n := by omega
        have hind := ih i hij' hjn'
        have hinc := hstep j hjlt
        push_cast
        nlinarith only [hind, hinc]

/-- The deterministic staircase bound under all-pair spacing. The positive
reference weight is retained to support the later normalization by that weight. -/
theorem countDiscrepancy_le_staircase_of_spacing
    (n k : ℕ) (w Z : ℕ → ℝ) (c R H : ℝ)
    (hkn : k ≤ n) (hc : 0 < c) (hw : ∀ j, j ≤ n → 0 ≤ w j)
    (hwk : 0 < w k) (hR : 0 ≤ R)
    (hratio : ∀ j, k < j → j ≤ n → w j ≤ R * w k)
    (hspace : ∀ i j, i ≤ j → j ≤ n → c * ((j : ℝ) - (i : ℝ)) ≤ Z j - Z i) :
    countDiscrepancy n k w Z H ≤
      w k * (-(if 0 < Z k - H then (1 : ℝ) else 0) +
        incomingFloorReward c R (Z k - H)) := by
  have hmono : ∀ i j, i ≤ j → j ≤ n → Z i ≤ Z j := by
    intro i j hij hjn
    have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have hnonneg := mul_nonneg hc.le (sub_nonneg.mpr hcast)
    have hspacing := hspace i j hij hjn
    linarith only [hnonneg, hspacing]
  have hk_mem : k ∈ range (n + 1) := mem_range.mpr (by omega)
  by_cases hz : 0 < Z k - H
  · have hkbad : ¬ Z k ≤ H := by linarith only [hz]
    have hsum : countDiscrepancy n k w Z H ≤
        ∑ j ∈ range (n + 1), if j = k then -w k else 0 := by
      unfold countDiscrepancy
      apply sum_le_sum
      intro j hj
      have hjn : j ≤ n := by have := mem_range.mp hj; omega
      by_cases hjk : j = k
      · subst j
        simp [hkbad]
      · by_cases hjle : j ≤ k
        · by_cases hjgood : Z j ≤ H
          · simp [hjk, hjle, hjgood]
          · simp only [ite_eq_right hjgood, ite_eq_left hjle, zero_sub,
              mul_neg, mul_one, ite_eq_right hjk]
            exact neg_nonpos.mpr (hw j hjn)
        · have hkj : k ≤ j := by omega
          have hjbad : ¬ Z j ≤ H := by
            have hm := hmono k j hkj hjn
            linarith only [hm, hz]
          simp [hjk, hjle, hjbad]
    have hq : -(Z k - H) / c ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [hz]) hc.le
    have hfloor : (Int.floor (-(Z k - H) / c) : ℝ) ≤ 0 := (Int.floor_le _).trans hq
    simpa only [sum_ite_eq', ite_eq_left hk_mem, incomingFloorReward,
      max_eq_left hfloor, mul_zero, add_zero, ite_eq_left hz, mul_neg_one] using hsum
  · have hq : 0 ≤ -(Z k - H) / c :=
      div_nonneg (by linarith only [hz]) hc.le
    let J := (range (n + 1)).filter (fun j => k < j ∧ Z j ≤ H)
    have hsubset : J ⊆ Ioc k (k + Nat.floor (-(Z k - H) / c)) := by
      intro j hj
      obtain ⟨hjrange, hkj, hjgood⟩ := mem_filter.mp hj
      have hjn : j ≤ n := by have := mem_range.mp hjrange; omega
      have hs := hspace k j hkj.le hjn
      have hjfloor : j - k ≤ Nat.floor (-(Z k - H) / c) := by
        apply Nat.le_floor
        rw [Nat.cast_sub hkj.le]
        apply (le_div_iff₀ hc).mpr
        nlinarith only [hs, hjgood]
      exact mem_Ioc.mpr ⟨hkj, by omega⟩
    have hcard : J.card ≤ Nat.floor (-(Z k - H) / c) := by
      have hh := card_le_card hsubset
      simpa only [Nat.card_Ioc, Nat.add_sub_cancel_left] using hh
    have hsum : countDiscrepancy n k w Z H ≤
        ∑ j ∈ range (n + 1), if k < j ∧ Z j ≤ H then R * w k else 0 := by
      unfold countDiscrepancy
      apply sum_le_sum
      intro j hj
      have hjn : j ≤ n := by have := mem_range.mp hj; omega
      by_cases hjle : j ≤ k
      · have hjnot : ¬ k < j := not_lt.mpr hjle
        by_cases hjgood : Z j ≤ H
        · simp [hjle, hjgood, hjnot]
        · simp only [ite_eq_right hjgood, ite_eq_left hjle, zero_sub,
            mul_neg, mul_one, hjnot, false_and, ite_eq_right (not_false)]
          exact neg_nonpos.mpr (hw j hjn)
      · have hkj : k < j := by omega
        by_cases hjgood : Z j ≤ H
        · simpa [hjgood, hjle, hkj] using hratio j hkj hjn
        · simp [hjle, hjgood]
    have hsum_eq :
        (∑ j ∈ range (n + 1), if k < j ∧ Z j ≤ H then R * w k else 0) =
          (J.card : ℝ) * (R * w k) := by
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
      rfl
    have hcard_real : (J.card : ℝ) ≤ (Nat.floor (-(Z k - H) / c) : ℝ) := by
      exact_mod_cast hcard
    have hpaid := mul_le_mul_of_nonneg_right hcard_real (mul_nonneg hR hwk.le)
    have hfloor : 0 ≤ (Int.floor (-(Z k - H) / c) : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr hq
    rw [hsum_eq] at hsum
    rw [natCast_floor_eq_intCast_floor hq] at hpaid
    simp only [ite_eq_right hz, neg_zero, zero_add, incomingFloorReward,
      max_eq_right hfloor]
    calc
      countDiscrepancy n k w Z H ≤ (J.card : ℝ) * (R * w k) := hsum
      _ ≤ (Int.floor (-(Z k - H) / c) : ℝ) * (R * w k) := hpaid
      _ = w k * (R * (Int.floor (-(Z k - H) / c) : ℝ)) := by ring

/-- The same finite-count bound from the manuscript's successor-gap hypothesis.
It covers `k = 0`, `k = n`, and every closed-event collision. -/
theorem countDiscrepancy_le_staircase
    (n k : ℕ) (w Z : ℕ → ℝ) (c R H : ℝ)
    (hkn : k ≤ n) (hc : 0 < c) (hw : ∀ j, j ≤ n → 0 ≤ w j)
    (hwk : 0 < w k) (hR : 0 ≤ R)
    (hratio : ∀ j, k < j → j ≤ n → w j ≤ R * w k)
    (hstep : ∀ j, j < n → c ≤ Z (j + 1) - Z j) :
    countDiscrepancy n k w Z H ≤
      w k * (-(if 0 < Z k - H then (1 : ℝ) else 0) +
        incomingFloorReward c R (Z k - H)) :=
  countDiscrepancy_le_staircase_of_spacing n k w Z c R H hkn hc hw hwk hR hratio
    (countSpacing_of_successor n Z c hstep)

end Sharp
