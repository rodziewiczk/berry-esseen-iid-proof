module

public import BerryEsseen.Certificates.StationaryBinomialPanels
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Integrating the stationary remainder over a truncated panel grid

Stop at the actual end of the integration interval. Every complete panel has
width 1/32. The last panel costs at most its full price because its price is
nonnegative. Only the upper bound on the integrand is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace BerryEsseen.StationaryPanels

theorem integral_le_of_certified_panels (B : ParameterBox) (m cap : ℕ)
    (cert : 10*panelTotal B m ≤ cap*32*prawitzGridScale) {f : ℝ → ℝ} {M : ℝ}
    (hM : M ∈ Icc 0 ((m:ℝ)/32)) (hf : ContinuousOn f (Icc 0 M))
    (hpanel : ∀ i : ℕ, i < m → ∀ u ∈ Icc (0:ℝ) M,
      u ∈ Icc ((i:ℝ)/32) (((i:ℝ)+1)/32) → f u ≤ (panelPrice B i:ℝ)/prawitzGridScale) :
    (∫ u in 0..M, f u) ≤ (cap:ℝ)/10 := by
  let cut (i : ℕ) : ℝ := min ((i:ℝ)/32) M
  have mem (i : ℕ) : cut i ∈ Icc 0 M :=
    ⟨le_min (by positivity) hM.1,min_le_right _ _⟩
  have mono (i : ℕ) : cut i ≤ cut (i+1) := by
    apply min_le_min_right
    push_cast
    linarith
  have integ {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ M) (hab : a ≤ b) :
      IntervalIntegrable f volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (hf.mono (Icc_subset_Icc ha hb))
  have pos : 0 < (prawitzGridScale:ℝ) := by norm_num [prawitzGridScale]
  have step (i : ℕ) (hi : i < m) :
      (∫ u in cut i..cut (i+1), f u) ≤ (panelPrice B i:ℝ)/(32*prawitzGridScale) := by
    by_cases past : M ≤ (i:ℝ)/32
    · have after : M ≤ ((i+1:ℕ):ℝ)/32 := by push_cast; linarith
      simp only [cut,min_eq_right past,min_eq_right after,intervalIntegral.integral_same]
      positivity
    · have start : cut i = (i:ℝ)/32 := min_eq_left (lt_of_not_ge past).le
      have stop : cut (i+1) ≤ ((i:ℝ)+1)/32 := by simp [cut]
      have h := intervalIntegral.integral_mono_on (mono i)
        (integ (mem i).1 (mem (i+1)).2 (mono i)) (intervalIntegrable_const (c:=(panelPrice B i:ℝ)/prawitzGridScale))
        (fun y hy => hpanel i hi y ⟨(mem i).1.trans hy.1,hy.2.trans (mem (i+1)).2⟩
          ⟨by simpa only [← start] using hy.1,hy.2.trans stop⟩)
      rw [intervalIntegral.integral_const,smul_eq_mul] at h
      have width : cut (i+1)-cut i ≤ 1/32 := by linarith only [start,stop]
      apply h.trans
      calc
        _ ≤ (1/32:ℝ)*((panelPrice B i:ℝ)/prawitzGridScale) :=
          mul_le_mul_of_nonneg_right width (by positivity)
        _ = _ := by ring
  have prefixBound (i : ℕ) (hi : i ≤ m) :
      (∫ u in 0..cut i, f u) ≤ (panelTotal B i:ℝ)/(32*prawitzGridScale) := by
    induction i with
    | zero => simp [cut,panelTotal,min_eq_left hM.1]
    | succ i ih =>
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (integ le_rfl (mem i).2 (mem i).1) (integ (mem i).1 (mem (i+1)).2 (mono i))]
      simpa only [panelTotal,Nat.cast_add,add_div] using add_le_add (ih (by omega)) (step i (by omega))
  have endcut : cut m = M := min_eq_right hM.2
  have bound := prefixBound m le_rfl
  rw [endcut] at bound
  apply bound.trans
  have realCert : 10*(panelTotal B m:ℝ) ≤ (cap:ℝ)*32*(prawitzGridScale:ℝ) := by exact_mod_cast cert
  apply (div_le_iff₀ (by positivity)).2
  linarith only [realCert]

theorem integral_le_of_panel_bounds (inner : Bool) {f : ℝ → ℝ} {M : ℝ}
    (hM : M ∈ Icc 0 15) (hf : ContinuousOn f (Icc 0 M))
    (hpanel : ∀ i : ℕ, i < 480 → ∀ u ∈ Icc (0:ℝ) M,
      u ∈ Icc ((i:ℝ)/32) (((i:ℝ)+1)/32) → f u ≤ (price inner i:ℝ)/prawitzGridScale) :
    (∫ u in 0..M, f u) ≤ if inner then (54/10:ℝ) else 8 := by
  have h := integral_le_of_certified_panels (coarseBox inner) 480
    (if inner then 54 else 80) (total_le inner) (by norm_num; exact hM) hf hpanel
  cases inner <;> norm_num at h ⊢ <;> exact h

end BerryEsseen.StationaryPanels
