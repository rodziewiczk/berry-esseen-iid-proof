module

public import BerryEsseen.Certificates.Bernstein
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum

/-!
# Exact polynomial certificate for the fifth Gaussian derivative

Seven closed Bernstein cells cover [0,32]. A positive-coefficient expansion
in u-32 covers the remaining ray. Each identity is checked by ring
normalization, and Bernstein soundness proves positivity on each whole cell.
The finite rational coefficient data are not treated as a numerical oracle.
-/

@[expose] public section
noncomputable section
namespace BerryEsseen

/-- Difference between a positive multiple of the sixth exponential Taylor
polynomial and the squared fifth Hermite polynomial, in u = x². -/
def gaussianFifthSqPoly (u : ℝ) : ℝ :=
  (625 / 16 : ℝ) * (1 + u + u^2/2 + u^3/6 + u^4/24 + u^5/120 + u^6/720) -
    u * (u^2 - 10*u + 15)^2

private def fifthCoeffs0 : Fin 7 → ℚ := ![625/16, 4525/192, 1715/128, 23909/3072, 111317/18432, 186107/24576, 1750577/147456]

private theorem fifthCell0 {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (1/2 : ℝ)) :
    0 < gaussianFifthSqPoly u := by
  have hid (t : ℝ) : gaussianFifthSqPoly
      (((0 : ℚ) : ℝ) + (((1/2 : ℚ) : ℝ) - ((0 : ℚ) : ℝ))*t) =
      bernsteinExpansion 6 (fun i => (fifthCoeffs0 i : ℝ)) t := by
    unfold gaussianFifthSqPoly fifthCoeffs0 bernsteinExpansion bernsteinBasis
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num [Nat.choose]
    ring
  have hc (i : Fin 7) : (1 : ℚ) ≤ fifthCoeffs0 i := by
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    norm_num [fifthCoeffs0]
  exact bernstein_pos_on_Icc_rat (a := 0) (b := 1/2) (m := 1)
    (by norm_num) hid (by norm_num) hc (by norm_num at hu ⊢; exact hu)

private def fifthCoeffs1 : Fin 7 → ℚ := ![1750577/147456, 18629/1152, 285523/12288, 300031/9216, 402761/9216, 21631/384, 161681/2304]

private theorem fifthCell1 {u : ℝ} (hu : u ∈ Set.Icc (1/2 : ℝ) (1 : ℝ)) :
    0 < gaussianFifthSqPoly u := by
  have hid (t : ℝ) : gaussianFifthSqPoly
      (((1/2 : ℚ) : ℝ) + (((1 : ℚ) : ℝ) - ((1/2 : ℚ) : ℝ))*t) =
      bernsteinExpansion 6 (fun i => (fifthCoeffs1 i : ℝ)) t := by
    unfold gaussianFifthSqPoly fifthCoeffs1 bernsteinExpansion bernsteinBasis
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num [Nat.choose]
    ring
  have hc (i : Fin 7) : (1 : ℚ) ≤ fifthCoeffs1 i := by
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    norm_num [fifthCoeffs1]
  exact bernstein_pos_on_Icc_rat (a := 1/2) (b := 1) (m := 1)
    (by norm_num) hid (by norm_num) hc (by norm_num at hu ⊢; exact hu)

private def fifthCoeffs2 : Fin 7 → ℚ := ![161681/2304, 75157/768, 150229/1152, 190865/1152, 19471/96, 69749/288, 41087/144]

private theorem fifthCell2 {u : ℝ} (hu : u ∈ Set.Icc (1 : ℝ) (2 : ℝ)) :
    0 < gaussianFifthSqPoly u := by
  have hid (t : ℝ) : gaussianFifthSqPoly
      (((1 : ℚ) : ℝ) + (((2 : ℚ) : ℝ) - ((1 : ℚ) : ℝ))*t) =
      bernsteinExpansion 6 (fun i => (fifthCoeffs2 i : ℝ)) t := by
    unfold gaussianFifthSqPoly fifthCoeffs2 bernsteinExpansion bernsteinBasis
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num [Nat.choose]
    ring
  have hc (i : Fin 7) : (1 : ℚ) ≤ fifthCoeffs2 i := by
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    norm_num [fifthCoeffs2]
  exact bernstein_pos_on_Icc_rat (a := 1) (b := 2) (m := 1)
    (by norm_num) hid (by norm_num) hc (by norm_num at hu ⊢; exact hu)

private def fifthCoeffs3 : Fin 7 → ℚ := ![41087/144, 6689/18, 22705/48, 86695/144, 113837/144, 26149/24, 226469/144]

private theorem fifthCell3 {u : ℝ} (hu : u ∈ Set.Icc (2 : ℝ) (4 : ℝ)) :
    0 < gaussianFifthSqPoly u := by
  have hid (t : ℝ) : gaussianFifthSqPoly
      (((2 : ℚ) : ℝ) + (((4 : ℚ) : ℝ) - ((2 : ℚ) : ℝ))*t) =
      bernsteinExpansion 6 (fun i => (fifthCoeffs3 i : ℝ)) t := by
    unfold gaussianFifthSqPoly fifthCoeffs3 bernsteinExpansion bernsteinBasis
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num [Nat.choose]
    ring
  have hc (i : Fin 7) : (1 : ℚ) ≤ fifthCoeffs3 i := by
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    norm_num [fifthCoeffs3]
  exact bernstein_pos_on_Icc_rat (a := 2) (b := 4) (m := 1)
    (by norm_num) hid (by norm_num) hc (by norm_num at hu ⊢; exact hu)

private def fifthCoeffs4 : Fin 7 → ℚ := ![226469/144, 121873/48, 610841/144, 1046959/144, 603599/48, 3106603/144, 5253473/144]

private theorem fifthCell4 {u : ℝ} (hu : u ∈ Set.Icc (4 : ℝ) (8 : ℝ)) :
    0 < gaussianFifthSqPoly u := by
  have hid (t : ℝ) : gaussianFifthSqPoly
      (((4 : ℚ) : ℝ) + (((8 : ℚ) : ℝ) - ((4 : ℚ) : ℝ))*t) =
      bernsteinExpansion 6 (fun i => (fifthCoeffs4 i : ℝ)) t := by
    unfold gaussianFifthSqPoly fifthCoeffs4 bernsteinExpansion bernsteinBasis
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num [Nat.choose]
    ring
  have hc (i : Fin 7) : (1 : ℚ) ≤ fifthCoeffs4 i := by
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    norm_num [fifthCoeffs4]
  exact bernstein_pos_on_Icc_rat (a := 4) (b := 8) (m := 1)
    (by norm_num) hid (by norm_num) hc (by norm_num at hu ⊢; exact hu)

private def fifthCoeffs5 : Fin 7 → ℚ := ![5253473/144, 9547213/144, 5748403/48, 30900229/144, 54902609/144, 32332607/48, 171852041/144]

private theorem fifthCell5 {u : ℝ} (hu : u ∈ Set.Icc (8 : ℝ) (16 : ℝ)) :
    0 < gaussianFifthSqPoly u := by
  have hid (t : ℝ) : gaussianFifthSqPoly
      (((8 : ℚ) : ℝ) + (((16 : ℚ) : ℝ) - ((8 : ℚ) : ℝ))*t) =
      bernsteinExpansion 6 (fun i => (fifthCoeffs5 i : ℝ)) t := by
    unfold gaussianFifthSqPoly fifthCoeffs5 bernsteinExpansion bernsteinBasis
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num [Nat.choose]
    ring
  have hc (i : Fin 7) : (1 : ℚ) ≤ fifthCoeffs5 i := by
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    norm_num [fifthCoeffs5]
  exact bernstein_pos_on_Icc_rat (a := 8) (b := 16) (m := 1)
    (by norm_num) hid (by norm_num) hc (by norm_num at hu ⊢; exact hu)

private def fifthCoeffs6 : Fin 7 → ℚ := ![171852041/144, 107186827/48, 602304953/144, 1131414865/144, 712316963/48, 4071803137/144, 7858861337/144]

private theorem fifthCell6 {u : ℝ} (hu : u ∈ Set.Icc (16 : ℝ) (32 : ℝ)) :
    0 < gaussianFifthSqPoly u := by
  have hid (t : ℝ) : gaussianFifthSqPoly
      (((16 : ℚ) : ℝ) + (((32 : ℚ) : ℝ) - ((16 : ℚ) : ℝ))*t) =
      bernsteinExpansion 6 (fun i => (fifthCoeffs6 i : ℝ)) t := by
    unfold gaussianFifthSqPoly fifthCoeffs6 bernsteinExpansion bernsteinBasis
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num [Nat.choose]
    ring
  have hc (i : Fin 7) : (1 : ℚ) ≤ fifthCoeffs6 i := by
    revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    norm_num [fifthCoeffs6]
  exact bernstein_pos_on_Icc_rat (a := 16) (b := 32) (m := 1)
    (by norm_num) hid (by norm_num) hc (by norm_num at hu ⊢; exact hu)

private theorem fifthTail {u : ℝ} (hu : 32 ≤ u) :
    0 < gaussianFifthSqPoly u := by
  have hs : 0 ≤ u - 32 := sub_nonneg.mpr hu
  have hid : gaussianFifthSqPoly u =
      7858861337/144 + (473382275/48)*(u-32) + (24117265/32)*(u-32)^2 +
      (9012595/288)*(u-32)^3 + (286865/384)*(u-32)^4 +
      (1247/128)*(u-32)^5 + (125/2304)*(u-32)^6 := by
    unfold gaussianFifthSqPoly
    ring
  rw [hid]
  positivity

/-- Strict positivity on the entire nonnegative ray, including all seven
cell boundaries and the tail transition u=32. -/
theorem gaussianFifthSqPoly_pos (u : ℝ) (hu : 0 ≤ u) :
    0 < gaussianFifthSqPoly u := by
  by_cases h0 : u ≤ (1/2 : ℝ)
  · exact fifthCell0 ⟨by linarith, h0⟩
  by_cases h1 : u ≤ (1 : ℝ)
  · exact fifthCell1 ⟨by linarith, h1⟩
  by_cases h2 : u ≤ (2 : ℝ)
  · exact fifthCell2 ⟨by linarith, h2⟩
  by_cases h3 : u ≤ (4 : ℝ)
  · exact fifthCell3 ⟨by linarith, h3⟩
  by_cases h4 : u ≤ (8 : ℝ)
  · exact fifthCell4 ⟨by linarith, h4⟩
  by_cases h5 : u ≤ (16 : ℝ)
  · exact fifthCell5 ⟨by linarith, h5⟩
  by_cases h6 : u ≤ (32 : ℝ)
  · exact fifthCell6 ⟨by linarith, h6⟩
  exact fifthTail (by linarith)

end BerryEsseen
