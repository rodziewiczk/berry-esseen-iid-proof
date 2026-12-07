module

public import BerryEsseen.Certificates.Stationary625Panels

/-! # Matching stationary quadrature bands to sample sizes

Both endpoints are closed, so either rule may be used at sample size 529. -/

@[expose] public section
namespace BerryEsseen.StationaryPanels
open Set

def ShortBand.samples : ShortBand → Set ℕ
  | .lower => Icc 421 529
  | .upper => Icc 529 700

theorem ShortBand.sample_bounds (w : ShortBand) {n : ℕ} (hn : n ∈ w.samples) :
    421 ≤ n ∧ n ≤ 700 ∧ 0 < (w.root:ℝ) ∧ (w.root:ℝ)^2 ≤ n ∧ (w.weight:ℝ) ≤ 7/5*(n:ℝ) := by
  cases w with
  | lower =>
    change 421 ≤ n ∧ n ≤ 529 at hn
    have low : (421:ℝ) ≤ n := by exact_mod_cast hn.1
    norm_num [root,weight]
    exact ⟨hn.1,by omega,by linarith only [low],by linarith only [low]⟩
  | upper =>
    change 529 ≤ n ∧ n ≤ 700 at hn
    have low : (529:ℝ) ≤ n := by exact_mod_cast hn.1
    norm_num [root,weight]
    exact ⟨by omega,hn.2,hn.1,by linarith only [low]⟩

theorem ShortBand.time_mem (w : ShortBand) {n : ℕ} (hn : n ∈ w.samples) :
    w.time.mem (1/Real.sqrt (n:ℝ)) := by
  have bounds := w.sample_bounds hn
  have pos : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have root := Real.le_sqrt_of_sq_le bounds.2.2.2.1
  cases w with
  | lower =>
    change 421 ≤ n ∧ n ≤ 529 at hn
    have top : Real.sqrt (n:ℝ) ≤ 23 := (Real.sqrt_le_left (by norm_num)).2 (by exact_mod_cast hn.2)
    apply band_mem (by decide)
    change (2051:ℝ)/47173 ≤ 1/Real.sqrt (n:ℝ) ∧ 1/Real.sqrt (n:ℝ) ≤ 2300/47173
    norm_num [ShortBand.root] at root
    constructor
    · exact (by norm_num : (2051:ℝ)/47173 ≤ 1/23).trans (one_div_le_one_div_of_le pos top)
    · exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2051/100) root).trans (by norm_num)
  | upper =>
    have top : Real.sqrt (n:ℝ) ≤ 27 := (Real.sqrt_le_left (by norm_num)).2
      (by exact_mod_cast (by omega : n ≤ 729))
    apply band_mem (by decide)
    change (23:ℝ)/621 ≤ 1/Real.sqrt (n:ℝ) ∧ 1/Real.sqrt (n:ℝ) ≤ 27/621
    norm_num [ShortBand.root] at root
    constructor
    · exact (by norm_num : (23:ℝ)/621 ≤ 1/27).trans (one_div_le_one_div_of_le pos top)
    · exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<23) root).trans (by norm_num)

end BerryEsseen.StationaryPanels
