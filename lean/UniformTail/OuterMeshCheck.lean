module
public import UniformTail.OuterMeshInterpolation

/-! A probability mesh endpoint can participate in a cell only for a
count within 1.03 of its mean: one count comes from the actual threshold
and at most 274/10000 from moving to the endpoint. -/

@[expose] public section
open Real Set
namespace BerryEsseen.BinaryGrid

def outerEndpoint (n a : ℕ) : Bool :=
  let b := n*a/10000
  (List.range 5).all fun j =>
    let k := b+j-2
    decide (n < k ∨ 10000*k+10300 < n*a ∨ n*a+10300 < 10000*k) || exteriorPoint n k a

def outerStrip (n a len : ℕ) : Bool :=
  (List.range (len+1)).all fun j => outerEndpoint n (a+j)

private theorem checked_endpoint {n k a : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (lo : 0 < a) (hi : a < 10000)
    (near : n*a ≤ 10000*k+10300 ∧ 10000*k ≤ n*a+10300)
    (checked : outerEndpoint n a) : binaryRightScore ((a:ℝ)/10000) n k ≤ 4093/10000 := by
  let b := n*a/10000
  have within : b ≤ k+2 ∧ k ≤ b+2 := by dsimp [b]; omega
  let j := k+2-b
  have mem : j ∈ List.range 5 := List.mem_range.mpr (by dsimp [j]; omega)
  have count : b+j-2=k := by dsimp [j]; omega
  have tested := List.all_eq_true.mp checked j mem
  change (decide (n < b+j-2 ∨ 10000*(b+j-2)+10300 < n*a ∨ n*a+10300 < 10000*(b+j-2)) ||
    exteriorPoint n (b+j-2) a) = true at tested
  rw [count] at tested
  have guard : ¬(n < k ∨ 10000*k+10300 < n*a ∨ n*a+10300 < 10000*k) := by omega
  simp only [decide_eq_false guard,Bool.false_or] at tested
  exact exteriorPoint_sound hn hk lo hi tested

theorem outerStrip_sound {n k a len : ℕ} (hn : 51 ≤ n) (ht : n ≤ 274) (hk : k ≤ n)
    (lo : 2500 ≤ a) (hi : a+len ≤ 5500) (length : 0 < len) (checked : outerStrip n a len)
    {p : ℝ} (mass : p ∈ Icc ((a:ℝ)/10000) (((a+len:ℕ):ℝ)/10000))
    (phase : |(k:ℝ)-(n:ℝ)*p| ≤ 1) : binaryRightScore p n k ≤ 4097/10000 := by
  obtain ⟨j,hlo,hhi,jl,ju⟩ := exterior_grid_cover length mass
  have endpoint {x : ℕ} (ax : a ≤ x) (xb : x ≤ a+len)
      (dist : |(x:ℝ)-10000*p| ≤ 1) : binaryRightScore ((x:ℝ)/10000) n k ≤ 4093/10000 := by
    have test := List.all_eq_true.mp checked (x-a) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le ax] at test
    have low := mul_le_mul_of_nonneg_left (abs_le.mp dist).1 (Nat.cast_nonneg n (α:=ℝ))
    have high := mul_le_mul_of_nonneg_left (abs_le.mp dist).2 (Nat.cast_nonneg n (α:=ℝ))
    have cap : (n:ℝ) ≤ 274 := by exact_mod_cast ht
    apply checked_endpoint (by omega) hk (by omega) (by omega) _ test
    constructor
    · exact_mod_cast (show (n:ℝ)*x ≤ 10000*k+10300 by linarith only [high,(abs_le.mp phase).1,cap])
    · exact_mod_cast (show (10000:ℝ)*k ≤ (n:ℝ)*x+10300 by linarith only [low,(abs_le.mp phase).2,cap])
  apply outer_score_of_endpoints hn ht hk (l:=(j:ℝ)/10000) (h:=((j:ℝ)+1)/10000)
    (by linarith only [show (2500:ℝ) ≤ j by exact_mod_cast lo.trans hlo])
    (by linarith only [show (j:ℝ)+1 ≤ 5500 by exact_mod_cast (show j+1≤5500 by omega)])
    ⟨by linarith only [jl],by linarith only [ju]⟩ (by ring) (by linarith only [phase])
  · exact endpoint hlo (by omega) (abs_le.mpr ⟨by linarith only [ju],by linarith only [jl]⟩)
  · simpa only [Nat.cast_add_one] using endpoint (x:=j+1) (by omega) (by omega)
      (by rw [Nat.cast_add_one]; exact abs_le.mpr ⟨by linarith only [ju],by linarith only [jl]⟩)

end BerryEsseen.BinaryGrid
#print axioms BerryEsseen.BinaryGrid.outerStrip_sound
