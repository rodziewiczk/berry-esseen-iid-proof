module

public import BerryEsseen.Certificates.StationaryBinomialPanels

/-! # Stationary Gaussian panels between 2,500 and 4,900 summands

Both endpoints of the inverse-square-root interval enter the signed polynomial
calculation. The coefficients of the two logarithms are enclosed separately
on each integration panel. The Gaussian cutoff 19/2 occupies exactly 304
panels of width 1/32.
-/

@[expose] public section
namespace BerryEsseen.StationaryPanels
open Set

def smallTime := band 5 7 350

theorem smallTime_mem {n : ℕ} (hn : 2500 ≤ n) (htop : n ≤ 4900) :
    smallTime.mem (1/Real.sqrt (n:ℝ)) := by
  have lo : 50 ≤ Real.sqrt (n:ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
  have hi : Real.sqrt (n:ℝ) ≤ 70 := (Real.sqrt_le_left (by norm_num)).2 (by exact_mod_cast htop)
  apply band_mem (by decide)
  exact ⟨(le_of_eq (by norm_num : ((5:ℕ):ℝ)/(350:ℕ) = 1/70)).trans
      (one_div_le_one_div_of_le (by linarith only [lo]) hi),
    (one_div_le_one_div_of_le (by norm_num) lo).trans (by norm_num)⟩

def smallInner (j : Fin 2) (k : Fin 4) : ParameterBox :=
  {narrowBox j k with invRoot := smallTime, refinedLog := true}

def smallOuter (right : Bool) : ParameterBox :=
  ⟨if right then band 422 430 1000 else band 408 416 1000,dBox,smallTime,true⟩

theorem smallOuter_cover {p : ℝ} (hp : p ∈ Icc (408/1000:ℝ) (430/1000))
    (off : p ≤ 416/1000 ∨ 422/1000 ≤ p) : ∃ right : Bool, (smallOuter right).prob.mem p := by
  rcases off with low|high
  · exact ⟨false,band_mem (by decide) ⟨hp.1,low⟩⟩
  · exact ⟨true,band_mem (by decide) ⟨high,hp.2⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallInner_total_le (j : Fin 2) (k : Fin 4) :
    10*panelTotal (smallInner j k) 304 ≤ 28*32*prawitzGridScale := by
  fin_cases j <;> fin_cases k <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallOuter_total_le (right : Bool) :
    10*panelTotal (smallOuter right) 304 ≤ 59*32*prawitzGridScale := by
  cases right <;> decide +kernel

end BerryEsseen.StationaryPanels
