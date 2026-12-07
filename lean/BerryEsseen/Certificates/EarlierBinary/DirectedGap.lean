module

public import BerryEsseen.Certificates.EarlierBinary.Panels
public import BerryEsseen.Analysis.BinaryIntervalReserve
public import BerryEsseen.Analysis.BinaryNeighborhoodConstants

/-! # Soundness of the published earlier finite binomial reserves -/

@[expose] public section
noncomputable section
open Set

namespace BerryEsseen.BinaryGrid

private theorem earlier_esseen_floor : (409732183/1000000000 : ℝ) < esseenConstant := by
  rw [esseenConstant_eq_phi0]
  have ht := certConstSqrt10_lower
  have hφ := phi0RatLo_lt
  norm_num [phi0RatLo] at hφ
  have hprod := mul_lt_mul_of_pos_right (add_lt_add_left ht 3)
    (by norm_num : (0:ℝ) < 398942280401/1000000000000)
  have hprod' := mul_le_mul_of_nonneg_left hφ.le (by positivity : (0:ℝ) ≤ 3+Real.sqrt 10)
  linarith only [hprod, hprod']

/-- A successful panel check pays precisely the reserve stored in the
companion. Both the published ceiling and the reserve are in billionths. -/
theorem earlierEpsilon_lt_gap_of_check {n i : ℕ} (hn : 0 < n) (hi : i < 500)
    (h : earlierPanelCheck n i = true) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hl : (i:ℝ) ≤ 500*p) (hu : 500*p ≤ (i:ℝ)+1) :
    (earlierEpsilon n i : ℝ)/1000000000 <
      esseenConstant - normalizedScore (standardizedBernoulli p hp) n := by
  have hs := earlierPanelCheck_sound hn hi h hp hl hu
  have he : earlierEpsilon n i ≤ 409732183 := by
    simp only [earlierPanelCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1
  have hround := Nat.div_mul_le_self (409732183 - earlierEpsilon n i) 100000
  have hb : earlierScoreBudget n i * 100000 + earlierEpsilon n i ≤ 409732183 := by
    unfold earlierScoreBudget
    exact (Nat.add_le_add_right hround _).trans_eq (Nat.sub_add_cancel he)
  have hb' : (earlierScoreBudget n i : ℝ) * 100000 + (earlierEpsilon n i : ℝ) ≤ 409732183 := by
    exact_mod_cast hb
  linarith only [hs,hb',earlier_esseen_floor]

/-- The earlier positive-39 target is C_E + K/39; every other earlier
finite comparison uses C_E. -/
def earlierTargetCharge (n : ℕ) : ℝ := if n = 39 then 741/(4000*39) else 0


/-- The companion computes its denominator with an integer square root of
a floored rational. This gives exactly the floor of the scaled real square
root used in the directed price. -/
theorem floor_scaled_sqrt_eq_integer_sqrt (v : ℝ) (hv : 0 ≤ v) (d : ℕ) :
    ⌊(d:ℝ) * Real.sqrt v⌋ = (Nat.sqrt ⌊(d:ℝ)^2 * v⌋₊ : ℤ) := by
  let m := ⌊(d:ℝ)^2*v⌋₊
  let k := Nat.sqrt m
  have h0 : 0 ≤ (d:ℝ)^2 * v := mul_nonneg (sq_nonneg _) hv
  have hlN : k^2 ≤ m := by simpa [k, pow_two] using Nat.sqrt_le m
  have huN : m < (k+1)^2 := Nat.lt_succ_sqrt' m
  have hl : (k:ℝ)^2 ≤ (d:ℝ)^2*v :=
    (show (k:ℝ)^2 ≤ m by exact_mod_cast hlN).trans (Nat.floor_le h0)
  have hu : (d:ℝ)^2*v < ((k:ℝ)+1)^2 := by
    have hlt := Nat.lt_floor_add_one ((d:ℝ)^2*v)
    have hint : (m:ℝ)+1 ≤ ((k:ℝ)+1)^2 := by exact_mod_cast (Nat.succ_le_of_lt huN)
    exact hlt.trans_le hint
  have hsq : ((d:ℝ)*Real.sqrt v)^2 = (d:ℝ)^2*v := by rw [mul_pow,Real.sq_sqrt hv]
  have hx : 0 ≤ (d:ℝ)*Real.sqrt v := by positivity
  have hkl : (k:ℝ) ≤ (d:ℝ)*Real.sqrt v := by nlinarith only [hl,hsq,hx,Nat.cast_nonneg (α:=ℝ) k]
  have hku : (d:ℝ)*Real.sqrt v < (k:ℝ)+1 := by nlinarith only [hu,hsq,hx,Nat.cast_nonneg (α:=ℝ) k]
  exact Int.floor_eq_iff.mpr ⟨by simpa using hkl, by simpa using hku⟩

/-- The price used by the companion at the right endpoint of a retained
subcell. Its square-root denominator is rounded upwards at 12 decimals,
and the result is rounded down at 10 decimals. -/
def earlierDirectedGap (n i : ℕ) (pHi : ℝ) : ℝ :=
  let v := pHi*(1-pHi)
  let s := ((⌊10^12 * Real.sqrt v⌋ : ℝ) + 1)/10^12
  let e := (earlierEpsilon n i : ℝ)/10^9 + earlierTargetCharge n
  (⌊10^10 * (e * ((1-2*v)/s))⌋ : ℝ)/10^10

/-- On any subcell of an accepted panel, the actual reference score pays
the exact directed price. Positivity of the stored reserve justifies using
the right endpoint in the bound for the decreasing third moment. -/
theorem earlierDirectedGap_le_of_check {n i : ℕ} (hn : 0 < n) (hi : i < 500)
    (h : earlierPanelCheck n i = true) {p pHi : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hl : (i:ℝ) ≤ 500*p) (hu : 500*p ≤ (i:ℝ)+1)
    (hp_le_hi : p ≤ pHi) (hhi_half : pHi ≤ 1/2) :
    earlierDirectedGap n i pHi ≤ rhoB p *
      (esseenConstant + earlierTargetCharge n - normalizedScore (standardizedBernoulli p hp) n) := by
  let v := pHi*(1-pHi)
  let s := ((⌊10^12 * Real.sqrt v⌋ : ℝ) + 1)/10^12
  let e := (earlierEpsilon n i : ℝ)/10^9 + earlierTargetCharge n
  have hhi_pos : 0 < pHi := hp.1.trans_le hp_le_hi
  have hv : 0 < v := mul_pos hhi_pos (by linarith)
  have hspos := Real.sqrt_pos.mpr hv
  have hs : Real.sqrt v ≤ s := by
    dsimp [s]
    apply (le_div_iff₀ (by norm_num)).mpr
    linarith only [Int.lt_floor_add_one ((10:ℝ)^12 * Real.sqrt v)]
  have hrat : (1-2*v)/s ≤ rhoB pHi := by
    calc
      _ ≤ (1-2*v)/Real.sqrt v := div_le_div_of_nonneg_left
        (by simpa [v,mul_assoc] using (one_sub_two_mul_self_sub_pos pHi).le) hspos hs
      _ = rhoB pHi := by unfold rhoB v; ring
  have hrho := rhoB_strictAntiOn_Ioc_half.antitoneOn
    (show p ∈ Ioc (0:ℝ) (1/2) from ⟨hp.1, hp_le_hi.trans hhi_half⟩)
    (show pHi ∈ Ioc (0:ℝ) (1/2) from ⟨hhi_pos,hhi_half⟩) hp_le_hi
  have he : 0 ≤ e := by dsimp [e, earlierTargetCharge]; split_ifs <;> positivity
  have hprice := earlierEpsilon_lt_gap_of_check hn hi h hp hl hu
  have hend : e ≤ esseenConstant + earlierTargetCharge n - normalizedScore (standardizedBernoulli p hp) n := by
    dsimp [e]
    norm_num only [Nat.reducePow, Nat.cast_ofNat]
    linarith only [hprice]
  calc
    earlierDirectedGap n i pHi ≤ e * ((1-2*v)/s) := by
      change (⌊10^10 * (e * ((1-2*v)/s))⌋ : ℝ) / 10^10 ≤ _
      apply (div_le_iff₀ (by norm_num)).mpr
      linarith only [Int.floor_le ((10:ℝ)^10 * (e * ((1-2*v)/s)))]
    _ ≤ e * rhoB p := mul_le_mul_of_nonneg_left (hrat.trans hrho) he
    _ ≤ _ := by rw [mul_comm e]; exact mul_le_mul_of_nonneg_left hend (rhoB_pos_of_mem_Ioo hp).le

end BerryEsseen.BinaryGrid
