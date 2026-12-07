module

public import BerryEsseen.Analysis.StationaryExteriorBelow625
import all BerryEsseen.Analysis.StationaryExteriorBelow625

/-! # Exterior stationary floor scores from 421 onward

The count interval intersects only a small subset of the probability mesh.
Each block checks five consecutive sample sizes. The endpoint estimates and
the curvature bound on each closed interval are shared with the 600–624 proof. -/

@[expose] public section
open Set
namespace BerryEsseen.BinaryGrid

private def five (b : ℕ) : Bool := (List.range 5).all fun j => narrowExterior (421+5*b+j)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem block00 : five 0 = true := by decide +kernel
private theorem block01 : five 1 = true := by decide +kernel
private theorem block02 : five 2 = true := by decide +kernel
private theorem block03 : five 3 = true := by decide +kernel
private theorem block04 : five 4 = true := by decide +kernel
private theorem block05 : five 5 = true := by decide +kernel
private theorem block06 : five 6 = true := by decide +kernel
private theorem block07 : five 7 = true := by decide +kernel
private theorem block08 : five 8 = true := by decide +kernel
private theorem block09 : five 9 = true := by decide +kernel
private theorem block10 : five 10 = true := by decide +kernel
private theorem block11 : five 11 = true := by decide +kernel
private theorem block12 : five 12 = true := by decide +kernel
private theorem block13 : five 13 = true := by decide +kernel
private theorem block14 : five 14 = true := by decide +kernel
private theorem block15 : five 15 = true := by decide +kernel
private theorem block16 : five 16 = true := by decide +kernel
private theorem block17 : five 17 = true := by decide +kernel
private theorem block18 : five 18 = true := by decide +kernel
private theorem block19 : five 19 = true := by decide +kernel
private theorem block20 : five 20 = true := by decide +kernel
private theorem block21 : five 21 = true := by decide +kernel
private theorem block22 : five 22 = true := by decide +kernel
private theorem block23 : five 23 = true := by decide +kernel
private theorem block24 : five 24 = true := by decide +kernel
private theorem block25 : five 25 = true := by decide +kernel
private theorem block26 : five 26 = true := by decide +kernel
private theorem block27 : five 27 = true := by decide +kernel
private theorem block28 : five 28 = true := by decide +kernel
private theorem block29 : five 29 = true := by decide +kernel
private theorem block30 : five 30 = true := by decide +kernel
private theorem block31 : five 31 = true := by decide +kernel
private theorem block32 : five 32 = true := by decide +kernel
private theorem block33 : five 33 = true := by decide +kernel
private theorem block34 : five 34 = true := by decide +kernel
private theorem block35 : five 35 = true := by decide +kernel

private theorem five_checked {b : ℕ} (hb : b < 36) : five b = true := by
  interval_cases b
  exacts [block00, block01, block02, block03, block04, block05,
    block06, block07, block08, block09, block10, block11,
    block12, block13, block14, block15, block16, block17,
    block18, block19, block20, block21, block22, block23,
    block24, block25, block26, block27, block28, block29,
    block30, block31, block32, block33, block34, block35]

private theorem exterior_checked {n : ℕ} (lo : 421 ≤ n) (hi : n < 600) : narrowExterior n = true := by
  have pass := five_checked (b:=(n-421)/5) (by omega)
  have eq : 421+5*((n-421)/5)+(n-421)%5 = n := by omega
  exact eq ▸ List.all_eq_true.mp pass ((n-421)%5) (List.mem_range.mpr (by omega))

/-- Every retained probability outside the central nineteen rows has positive
binomial score at most 0.4097 throughout the closed stationary phase band. -/
theorem exterior_binomial_score_421_through_624 {n k : ℕ} (hn : 421 ≤ n) (ht : n ≤ 624) {p : ℝ}
    (hp : p ∈ Icc (384/1000:ℝ) (398/1000) ∨ p ∈ Icc (436/1000:ℝ) (442/1000))
    (phase : (n:ℝ)*p-k ∈ Icc (238/1000) (445/1000)) :
    binaryRightScore p n k ≤ 4097/10000 := by
  by_cases later : 600 ≤ n
  · exact exterior_binomial_score_600_through_624 later ht hp phase
  have cert := exterior_checked hn (by omega)
  simp only [narrowExterior,Bool.and_eq_true] at cert
  rcases hp with hp|hp
  · exact narrowStrip_sound (by omega) (by omega) (by decide) (by decide) (by decide) cert.1
      ⟨by norm_num at *;linarith only [hp.1],by norm_num at *;linarith only [hp.2]⟩ phase
  · exact narrowStrip_sound (by omega) (by omega) (by decide) (by decide) (by decide) cert.2
      ⟨by norm_num at *;linarith only [hp.1],by norm_num at *;linarith only [hp.2]⟩ phase

end BerryEsseen.BinaryGrid
