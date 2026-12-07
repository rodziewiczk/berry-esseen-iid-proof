module

public import BerryEsseen.Analysis.StationaryExteriorScore
import all BerryEsseen.Analysis.StationaryExteriorScore

/-! A curvature bound between adjacent rational endpoints. The sample
size is at most 274, so n / √n ≤ 17. The mesh contains only jumps within
two counts of the mean and its variance stays above 0.16. -/

@[expose] public section
open Real Set
namespace BerryEsseen.BinaryGrid

theorem outer_mesh_curvature {n k : ℕ} (hn : 51 ≤ n) (top : n ≤ 274) (hk : k ≤ n)
    {l h : ℝ} (lower : 1/4 ≤ l) (upper : h ≤ 55/100) (order : l ≤ h)
    (variance : 4/25 ≤ l*(1-h)) (location : binaryCellAffineCap k (n-1:ℕ) l h ≤ 3) :
    binaryCellCurvatureCap n k (k+1) 1 (4097/10000) l h (Real.sqrt n) (2/5) ≤ 200000 := by
  let t := Real.sqrt (n:ℝ)
  let V := l*(1-h)
  let A := (k:ℝ)*(1-l)+((n:ℝ)-k)*h
  have tpos : 0 < t := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<n by omega))
  have small : t ≤ 17 := (Real.sqrt_le_left (by norm_num)).mpr
    (by linarith only [show (n:ℝ) ≤ 274 by exact_mod_cast top])
  have ratio : (n:ℝ) ≤ 17*t := by
    have H := mul_le_mul_of_nonneg_right small tpos.le
    have sq : t^2 = (n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    nlinarith only [H,sq]
  have nk : (k:ℝ) ≤ n := by exact_mod_cast hk
  have An : A ≤ n := by
    have L := mul_le_mul_of_nonneg_left (show 1-l ≤ 1 by linarith only [lower]) (Nat.cast_nonneg k (α:=ℝ))
    have R := mul_le_mul_of_nonneg_left (show h ≤ 1 by linarith only [upper]) (sub_nonneg.mpr nk)
    dsimp [A]; linarith only [L,R]
  have Apos : 0 ≤ A := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [order,upper]))
    (mul_nonneg (sub_nonneg.mpr nk) (by linarith only [lower,order]))
  have v : (4/25:ℝ) ≤ V := variance
  have vp : 0 < V := by linarith only [v]
  have v2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4/25) v 2
  have tv := mul_le_mul_of_nonneg_left v tpos.le
  have tv2 := mul_le_mul_of_nonneg_left v2 tpos.le
  have slope : binaryCellAtomSlopeCap n k l h t (2/5) ≤ 133 := by
    change A/(2*t*(V*(2/5))) ≤ 133
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [An,ratio,tv]
  have slope0 : 0 ≤ binaryCellAtomSlopeCap n k l h t (2/5) := by
    change 0 ≤ A/(2*t*(V*(2/5))); positivity
  have curv : binaryCellAtomCurvatureCap n k l h t (2/5) ≤ 1400 := by
    have absn : |(n:ℝ)-2*k| ≤ n := abs_le.mpr
      ⟨by linarith only [nk],by linarith only [Nat.cast_nonneg k (α:=ℝ)]⟩
    have L : binaryCellAffineCap 1 2 l h ≤ 1 := by
      unfold binaryCellAffineCap; apply max_le <;> apply abs_le.mpr <;> constructor <;> linarith only [lower,upper,order]
    have first : |(n:ℝ)-2*k|/(2*t*(V*(2/5))) ≤ 133 := by
      apply (div_le_iff₀ (by positivity)).mpr; linarith only [absn,ratio,tv]
    have second : 3*A*binaryCellAffineCap 1 2 l h/(4*t*(V^2*(2/5))) ≤ 1250 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [mul_le_mul_of_nonneg_left L (show 0≤3*A by positivity),An,ratio,tv2]
    change _ + _ ≤ (1400:ℝ); linarith only [first,second]
  have F : (n:ℝ)*binaryCellMassCap n (k+1) l h*binaryCellAffineCap k (n-1:ℕ) l h/V ≤ 5200 := by
    apply (div_le_iff₀ vp).mpr
    have mass := cell_mass_le_one (n:=n) (k:=k) order (by linarith only [lower]) (by linarith only [upper])
    have prod := mul_le_mul (mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg n (α:=ℝ))) location
      ((abs_nonneg _).trans (le_max_left _ _)) (by positivity)
    linarith only [prod,v,show (n:ℝ) ≤ 274 by exact_mod_cast top]
  have R : (3/(2/5:ℝ))/(4*V^2) ≤ 74 := by
    apply (div_le_iff₀ (by positivity)).mpr; linarith only [v2]
  unfold binaryCellCurvatureCap
  simp only [Nat.add_sub_cancel,abs_one,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4097/10000),one_mul]
  have sum := add_le_add F (add_le_add
    (mul_le_mul_of_nonneg_left curv (by norm_num : (0:ℝ) ≤ 2/5))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ slope0 slope 2) (by norm_num : (0:ℝ) ≤ 1/4)))
  have scaled := mul_le_mul_of_nonneg_left sum (show 0 ≤ (n:ℝ)/t by positivity)
  have tr : (n:ℝ)/t ≤ 17 := (div_le_iff₀ tpos).mpr ratio
  change _ ≤ (200000:ℝ)
  linarith only [scaled,tr,R]

end BerryEsseen.BinaryGrid
#print axioms BerryEsseen.BinaryGrid.outer_mesh_curvature
