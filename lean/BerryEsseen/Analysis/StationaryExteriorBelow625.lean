module

public import BerryEsseen.Analysis.StationaryExteriorScore

/-! # The exterior Bernoulli probabilities immediately below 625

The two strips extend from 0.384 to 0.398 and from 0.436 to 0.442.
The only grid cells requiring endpoint evaluations are those intersecting
the stationary phase interval [0.238, 0.445]. All interval endpoints are
included in the result. -/

@[expose] public section
open Set
namespace BerryEsseen.BinaryGrid

private def narrowCell (n a : ℕ) : Bool :=
  let k := n*(a+1)/10000
  decide (n*(a+1)*1000 < (1000*k+238)*10000 ∨
    (1000*k+445)*10000 < n*a*1000) || exteriorCell n a

private def narrowStrip (n a len : ℕ) : Bool :=
  (List.range len).all fun t => narrowCell n (a+t)

private def narrowExterior (n : ℕ) : Bool :=
  narrowStrip n 3840 140 && narrowStrip n 4360 60

private theorem narrowStrip_sound {a n k len : ℕ} (hn : 421 ≤ n) (ht : n ≤ 749)
    (alo : 3800 ≤ a) (ahi : a+len ≤ 4450) (lenpos : 0<len)
    (verified : narrowStrip n a len = true) {p : ℝ}
    (hp : p ∈ Icc ((a:ℝ)/10000) (((a+len:ℕ):ℝ)/10000))
    (phase : (n:ℝ)*p-k ∈ Icc (238/1000) (445/1000)) :
    binaryRightScore p n k ≤ 4097/10000 := by
  obtain ⟨j,hlo,hhi,lo,hi⟩ := exterior_grid_cover lenpos hp
  have broad : (n:ℝ)*p-k ∈ Icc 0 (63/100) :=
    ⟨by linarith only [phase.1],by linarith only [phase.2]⟩
  have count := exterior_count ht lo hi broad
  have left := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg n (α:=ℝ))
  have right := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n (α:=ℝ))
  have a1 : (1000*k+238)*10000 ≤ n*(j+1)*1000 := by
    exact_mod_cast (by linarith only [phase.1,right] :
      ((1000:ℝ)*k+238)*10000 ≤ (n:ℝ)*(j+1)*1000)
  have a2 : n*j*1000 ≤ (1000*k+445)*10000 := by
    exact_mod_cast (by linarith only [phase.2,left] :
      (n:ℝ)*j*1000 ≤ ((1000:ℝ)*k+445)*10000)
  have hit := List.all_eq_true.mp verified (j-a) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hlo] at hit
  simp only [narrowCell,count,not_lt_of_ge a1,not_lt_of_ge a2,or_self,decide_false,
    Bool.false_or] at hit
  exact exteriorCell_sound hn ht (by omega) (by omega) lo hi broad hit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checked600 : narrowExterior 600 = true := by decide +kernel
private theorem checked601 : narrowExterior 601 = true := by decide +kernel
private theorem checked602 : narrowExterior 602 = true := by decide +kernel
private theorem checked603 : narrowExterior 603 = true := by decide +kernel
private theorem checked604 : narrowExterior 604 = true := by decide +kernel
private theorem checked605 : narrowExterior 605 = true := by decide +kernel
private theorem checked606 : narrowExterior 606 = true := by decide +kernel
private theorem checked607 : narrowExterior 607 = true := by decide +kernel
private theorem checked608 : narrowExterior 608 = true := by decide +kernel
private theorem checked609 : narrowExterior 609 = true := by decide +kernel
private theorem checked610 : narrowExterior 610 = true := by decide +kernel
private theorem checked611 : narrowExterior 611 = true := by decide +kernel
private theorem checked612 : narrowExterior 612 = true := by decide +kernel
private theorem checked613 : narrowExterior 613 = true := by decide +kernel
private theorem checked614 : narrowExterior 614 = true := by decide +kernel
private theorem checked615 : narrowExterior 615 = true := by decide +kernel
private theorem checked616 : narrowExterior 616 = true := by decide +kernel
private theorem checked617 : narrowExterior 617 = true := by decide +kernel
private theorem checked618 : narrowExterior 618 = true := by decide +kernel
private theorem checked619 : narrowExterior 619 = true := by decide +kernel
private theorem checked620 : narrowExterior 620 = true := by decide +kernel
private theorem checked621 : narrowExterior 621 = true := by decide +kernel
private theorem checked622 : narrowExterior 622 = true := by decide +kernel
private theorem checked623 : narrowExterior 623 = true := by decide +kernel
private theorem checked624 : narrowExterior 624 = true := by decide +kernel

private theorem narrowExterior_checked {n : ℕ} (lo : 600 ≤ n) (hi : n ≤ 624) :
    narrowExterior n = true := by
  interval_cases n
  exacts [checked600, checked601, checked602, checked603, checked604,
    checked605, checked606, checked607, checked608, checked609,
    checked610, checked611, checked612, checked613, checked614,
    checked615, checked616, checked617, checked618, checked619,
    checked620, checked621, checked622, checked623, checked624]

/-- A direct finite score bound on every stationary exterior candidate
in the 25 sample sizes immediately below 625. -/
theorem exterior_binomial_score_600_through_624 {n k : ℕ} (hn : 600 ≤ n) (ht : n ≤ 624) {p : ℝ}
    (hp : p ∈ Icc (384/1000:ℝ) (398/1000) ∨ p ∈ Icc (436/1000:ℝ) (442/1000))
    (phase : (n:ℝ)*p-k ∈ Icc (238/1000) (445/1000)) :
    binaryRightScore p n k ≤ 4097/10000 := by
  have cert := narrowExterior_checked hn ht
  simp only [narrowExterior,Bool.and_eq_true] at cert
  rcases hp with hp|hp
  · exact narrowStrip_sound (by omega) (by omega) (by decide) (by decide) (by decide) cert.1
      ⟨by norm_num at *;linarith only [hp.1],by norm_num at *;linarith only [hp.2]⟩ phase
  · exact narrowStrip_sound (by omega) (by omega) (by decide) (by decide) (by decide) cert.2
      ⟨by norm_num at *;linarith only [hp.1],by norm_num at *;linarith only [hp.2]⟩ phase

end BerryEsseen.BinaryGrid
