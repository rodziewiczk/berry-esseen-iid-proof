module
public import UniformTail.OuterMeshCurvature

/-! Interpolate the binomial score between two rational endpoints in the
outer probability strips. The curvature costs at most 0.00025 per mesh
cell, within the difference between the endpoint and target prices. -/

@[expose] public section
open Real Set
namespace BerryEsseen.BinaryGrid

theorem outer_score_of_endpoints {n k : ℕ} (hn : 51 ≤ n) (top : n ≤ 274) (hk : k ≤ n)
    {l h p : ℝ} (lower : 1/4 ≤ l) (upper : h ≤ 55/100) (mass : p ∈ Icc l h)
    (width : h-l=1/10000) (phase : |(k:ℝ)-(n:ℝ)*p| ≤ 2)
    (left : binaryRightScore l n k ≤ 4093/10000) (right : binaryRightScore h n k ≤ 4093/10000) :
    binaryRightScore p n k ≤ 4097/10000 := by
  have order := mass.1.trans mass.2
  have variance : 4/25 ≤ l*(1-h) := by
    have quad := mul_nonneg (by linarith only [lower] : 0 ≤ l-1/4)
      (by linarith only [order,upper] : 0 ≤ 3/4-l)
    rw [show h=l+1/10000 by linarith only [width]]
    nlinarith only [quad,order,upper]
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have root := Real.sq_sqrt pos.le
  have chord := binaryParameterExcess_le_cell_chord (n:=n) (m:=k+1) (by omega) hk (by omega)
    1 (4097/10000) (by linarith only [lower]) (by linarith only [upper]) mass
    (t:=Real.sqrt n) (r:=2/5) (Real.sqrt_pos.mpr pos) root.le (by norm_num) (by linarith only [variance])
  have location : binaryCellAffineCap k (n-1:ℕ) l h ≤ 3 := by
    have prev : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    have a := mul_le_mul_of_nonneg_left mass.1 pos.le
    have b := mul_le_mul_of_nonneg_left mass.2 pos.le
    have span : (n:ℝ)*(h-l) ≤ 274/10000 := by
      rw [width]; linarith only [show (n:ℝ) ≤ 274 by exact_mod_cast top]
    unfold binaryCellAffineCap; rw [prev]
    apply max_le <;> apply abs_le.mpr <;> constructor <;>
      linarith only [a,b,span,order,lower,upper,(abs_le.mp phase).1,(abs_le.mp phase).2]
  have cost := outer_mesh_curvature hn top hk lower upper order variance location
  have excess (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      binaryParameterExcess n k (k+1) 1 (4097/10000) x =
      (binaryRightScore x n k-4097/10000)*rhoB x := by
    unfold binaryParameterExcess binaryRightScore binaryRightError
    field_simp [(rhoB_pos_of_mem_Ioo hx).ne']
  have edge (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (hb : binaryRightScore x n k ≤ 4093/10000) :
      binaryParameterExcess n k (k+1) 1 (4097/10000) x ≤ -(4/10000) := by
    rw [excess x hx]
    have u := mul_le_mul_of_nonneg_right hb (rhoB_pos_of_mem_Ioo hx).le
    linarith only [one_le_rhoB_of_mem_Ioo hx,u]
  have endpoints := max_le (edge l ⟨by linarith only [lower],by linarith only [order,upper]⟩ left)
    (edge h ⟨by linarith only [lower,order],by linarith only [upper]⟩ right)
  have ip : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [mass.1,lower],by linarith only [mass.2,upper]⟩
  rw [width,excess p ip] at chord
  by_contra! above
  have positive := mul_pos (sub_pos.mpr above) (rhoB_pos_of_mem_Ioo ip)
  linarith only [chord,endpoints,cost,positive]

end BerryEsseen.BinaryGrid
#print axioms BerryEsseen.BinaryGrid.outer_score_of_endpoints
