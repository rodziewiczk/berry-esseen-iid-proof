module

public import BerryEsseen.Analysis.StationaryExteriorScore
public import BerryEsseen.Certificates.StationaryExteriorChecks

public section
open Set
namespace BerryEsseen.BinaryGrid

/-- The exterior directional score on all three residual rows, including
their internal and external probability boundaries. -/
theorem exterior_binomial_score_700_through_749 {n k : ℕ} (hn : 700 ≤ n) (ht : n ≤ 749) {p : ℝ}
    (hp : p ∈ Icc (394/1000:ℝ) (398/1000) ∨ p ∈ Icc (436/1000:ℝ) (438/1000))
    (phase : (n:ℝ)*p-k ∈ Icc 0 (63/100)) :
    binaryRightScore p n k ≤ 4097/10000 := by
  have cert := exteriorTwosides_checked hn (by omega : n<750)
  simp only [exteriorTwosides,Bool.and_eq_true] at cert
  rcases hp with hp|hp
  · exact exteriorStrip_sound (by omega) ht (by decide) (by decide) (by decide) cert.1
      ⟨by norm_num at *;linarith only [hp.1],by norm_num at *;linarith only [hp.2]⟩ phase
  · exact exteriorStrip_sound (by omega) ht (by decide) (by decide) (by decide) cert.2
      ⟨by norm_num at *;linarith only [hp.1],by norm_num at *;linarith only [hp.2]⟩ phase

/-- Moving a proposed exterior strip into the critical region breaks its
endpoint budget. This regression prevents vacuous acceptance of all strips. -/
example : exteriorStrip 700 4190 1 = false := by decide +kernel

end BerryEsseen.BinaryGrid
