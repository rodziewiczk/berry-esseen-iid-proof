module

public import BerryEsseen.Certificates.StationaryLowCover
public import BerryEsseen.Certificates.Stationary421Cover
public import BerryEsseen.Analysis.StationaryLowerCell
public import BerryEsseen.Analysis.StationaryLowPanelIntegral

/-! # The stationary count comparison through 2,916

Every probability/count pair belongs to a certified closed cell. The
probability bounds give its inverse standard deviation and the cell's
quadrature sum pays the error in the second-order score estimate.
-/

@[expose] public section
noncomputable section
namespace BerryEsseen
open Set StationaryPanels

/-- The full manuscript margin throughout the nineteen central probability
rows, independent of attainment, stationarity, or any predecessor bound. -/
theorem stationary_binomial_atom_reserve_700_through_2916 {p : ℝ} {n k : ℕ}
    (hp : p ∈ Icc (398/1000:ℝ) (436/1000)) (hn : 700 ≤ n) (htop : n ≤ 2916)
    (hd : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  obtain ⟨B,cap,⟨lo,hi,hs,margin,capHi,cert⟩,pr,disp⟩ := low_cell_cover hp hd
  have sigma := lower_cell_sigma_mem B hs lo hi pr
  have phase : B.phase.mem ((k:ℝ)-(n:ℝ)*p) := by
    simpa only [LowBox.phase,neg_neg] using DInterval.mem_neg (band_mem (by decide) disp)
  exact lower_cell_score_lt B cap capHi margin hp pr hn htop hd
    (core_bound_low B hp hn htop hd (band_mem (by decide) pr) phase sigma cert)

/-- The two shorter time bands supply the same full margin on all nineteen rows
for sample sizes from 421. -/
theorem stationary_binomial_atom_reserve_421_through_2916 {p : ℝ} {n k : ℕ}
    (hp : p ∈ Icc (398/1000:ℝ) (436/1000)) (hn : 421 ≤ n) (htop : n ≤ 2916)
    (hd : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  by_cases large : 700 ≤ n
  · exact stationary_binomial_atom_reserve_700_through_2916 hp large htop hd
  let w : ShortBand := if 529 ≤ n then .upper else .lower
  have band : n ∈ w.samples := by
    dsimp only [w]; split
    · exact ⟨by omega,by omega⟩
    · exact ⟨hn,by omega⟩
  have covered : ∃ (B : LowBox) (cap : ℕ), B.AcceptsShort w cap ∧
      p ∈ Icc ((B.pLo:ℝ)/1000) ((B.pHi:ℝ)/1000) ∧
      -((k:ℝ)-(n:ℝ)*p) ∈ Icc ((B.dLo:ℝ)/1000) ((B.dHi:ℝ)/1000) := by
    dsimp only [w]; split
    · exact cell_cover_529 hp hd
    · exact cell_cover_421 hp hd
  obtain ⟨B,cap,⟨lo,hi,hs,margin,capHi,cert⟩,pr,disp⟩ := covered
  have sigma := lower_cell_sigma_mem B hs lo hi pr
  have phase : B.phase.mem ((k:ℝ)-(n:ℝ)*p) := by
    simpa only [LowBox.phase,neg_neg] using DInterval.mem_neg (band_mem (by decide) disp)
  exact cell_score_lt_short w B cap capHi margin hp pr band hd
    (core_bound_short w B hp band hd (band_mem (by decide) pr) phase sigma cert)

/-- The shorter time band supplies the same full margin on all nineteen rows
for sample sizes from 625. -/
theorem stationary_binomial_atom_reserve_625_through_2916 {p : ℝ} {n k : ℕ}
    (hp : p ∈ Icc (398/1000:ℝ) (436/1000)) (hn : 625 ≤ n) (htop : n ≤ 2916)
    (hd : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  exact stationary_binomial_atom_reserve_421_through_2916 hp (by omega) htop hd

/-- The nineteen-row comparison on the previously registered interval. -/
theorem stationary_binomial_atom_reserve_1000_through_2916 {p : ℝ} {n k : ℕ}
    (hp : p ∈ Icc (398/1000:ℝ) (436/1000)) (hn : 1000 ≤ n) (htop : n ≤ 2916)
    (hd : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  exact stationary_binomial_atom_reserve_700_through_2916 hp (by omega) htop hd

/-- On the eleven inner probability rows the same scalar margin holds
for every n ≥ 700, with no upper cutoff or predecessor hypothesis. -/
theorem stationary_binomial_atom_full_reserve_from_700 {p : ℝ} {n k : ℕ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) (hn : 700 ≤ n)
    (hd : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  by_cases old : 2500 ≤ n
  · exact stationary_binomial_atom_full_reserve_from_2500 hp old hd
  exact stationary_binomial_atom_reserve_700_through_2916
    ⟨by linarith only [hp.1],by linarith only [hp.2]⟩ hn (by omega) hd

/-- On the eleven inner probability rows the same scalar margin holds
for every n ≥ 421, with no upper cutoff or predecessor hypothesis. -/
theorem stationary_binomial_atom_full_reserve_from_421 {p : ℝ} {n k : ℕ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) (hn : 421 ≤ n)
    (hd : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  by_cases old : 2500 ≤ n
  · exact stationary_binomial_atom_full_reserve_from_2500 hp old hd
  exact stationary_binomial_atom_reserve_421_through_2916
    ⟨by linarith only [hp.1],by linarith only [hp.2]⟩ hn (by omega) hd

/-- On the eleven inner probability rows the same scalar margin holds
for every n ≥ 625, with no upper cutoff or predecessor hypothesis. -/
theorem stationary_binomial_atom_full_reserve_from_625 {p : ℝ} {n k : ℕ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) (hn : 625 ≤ n)
    (hd : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  exact stationary_binomial_atom_full_reserve_from_421 hp (by omega) hd

/-- On the eleven inner probability rows the same scalar margin holds
for every n ≥ 1,000, with no upper cutoff or predecessor hypothesis. -/
theorem stationary_binomial_atom_full_reserve_from_1000 {p : ℝ} {n k : ℕ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) (hn : 1000 ≤ n)
    (hd : (k:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  exact stationary_binomial_atom_full_reserve_from_700 hp (by omega) hd

-- On the critical strip, an excessive cap exhausts the score margin.
-- A cap of one hundredth underprices the integral even on the upper
-- time slab, and rounding the lower inverse-deviation endpoint up loses coverage.
private def critical625 : LowBox := ⟨418,419,238,289,20267,20275⟩

example : ¬ critical625.Margin625 137 := by decide +kernel
example : ¬ critical625.ShortMargin .upper 124 := by decide +kernel
example : ¬ critical625.ShortMargin .lower 109 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
example : ¬ critical625.Accepts625 1 := by decide +kernel

example : ¬ ({ critical625 with sLo := 20269 } : LowBox).SigmaValid := by decide +kernel

end BerryEsseen
