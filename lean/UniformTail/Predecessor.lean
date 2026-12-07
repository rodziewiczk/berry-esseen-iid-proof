module

public import Sharp.FixedIndexScore
public import Sharp.BinomialWindow

/-! The one-step smoothing recurrence can be bounded once at the smallest
allowed sample size. All square-root corrections decrease as n increases. -/

@[expose] public section
open Real BerryEsseen
namespace Sharp.UniformTail

def smoothingUpper (N : ℕ) : ℚ :=
  let m : ℚ := N-1
  let s := RationalRoot.upper (N/m)
  let cap := 40974/100000
  cap+(cap/2+s/15+2*s/(25*RationalRoot.lower m))/m

theorem smoothing_upper {N n : ℕ} (hN : 2 ≤ N) (hn : N ≤ n)
    (rootPositive : 0 < RationalRoot.lower ((N:ℚ)-1))
    (previous : optimalConstant (n-1) ≤ esseenConstant) :
    optimalConstant n ≤ (smoothingUpper N:ℝ) := by
  let m : ℝ := n-1
  let m₀ : ℝ := N-1
  let s := Real.sqrt ((n:ℝ)/m)
  let upper := RationalRoot.upper ((N:ℚ)/((N:ℚ)-1))
  let lower := RationalRoot.lower ((N:ℚ)-1)
  have np : 2 ≤ n := hN.trans hn
  have nNat : 1 ≤ n := by omega
  have m₀pos : 0 < m₀ := by dsimp [m₀]; exact sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have order : m₀ ≤ m := sub_le_sub_right (by exact_mod_cast hn) _
  have mpos := m₀pos.trans_le order
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have Npos : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have scale : (n:ℝ)/m ≤ (N:ℝ)/m₀ := (div_le_div_iff₀ mpos m₀pos).mpr (by
    dsimp [m,m₀]; nlinarith only [show (N:ℝ) ≤ n by exact_mod_cast hn])
  have nq : 0 ≤ (N:ℚ)/((N:ℚ)-1) := div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ N)))
  have sp := (RationalRoot.real_bounds nq).2
  push_cast at sp
  have hi : s ≤ (upper:ℝ) := (Real.sqrt_le_sqrt scale).trans sp
  have lo : 1 ≤ s := (Real.le_sqrt (by norm_num) (div_nonneg npos.le mpos.le)).mpr
    (by rw [le_div_iff₀ mpos];dsimp [m];linarith)
  have rp : (0:ℝ) < lower := (Rat.cast_pos (K:=ℝ)).mpr rootPositive
  have root := (RationalRoot.real_bounds (x:=(N:ℚ)-1) (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ N)))).1
  push_cast at root
  have rl : (lower:ℝ) ≤ Real.sqrt m := root.trans (Real.sqrt_le_sqrt order)
  have shift : esseenConstant/(s+1) ≤ (40974/100000:ℝ)/2 :=
    div_le_div₀ (by norm_num) esseen_enclosure.2 (by norm_num) (by linarith)
  have last : 2*s/(25*Real.sqrt m) ≤ 2*(upper:ℝ)/(25*(lower:ℝ)) :=
    div_le_div₀ (by linarith only [lo,hi]) (by linarith only [hi]) (by positivity) (by linarith only [rl])
  let price := (40974/100000:ℝ)/2+(upper:ℝ)/15+2*(upper:ℝ)/(25*(lower:ℝ))
  have price0 : 0 ≤ price := by have : (0:ℝ) ≤ upper := (by norm_num : (0:ℝ) ≤ 1).trans (lo.trans hi);dsimp [price]; positivity
  have raw := scaled_excess_le_of_pred_le_esseenConstant np previous
  simp only [Nat.cast_sub nNat,Nat.cast_one] at raw
  have pieces := add_le_add (add_le_add shift (div_le_div_of_nonneg_right hi (by norm_num : (0:ℝ) ≤ 15))) last
  have scaled := raw.trans (mul_le_mul_of_nonneg_left pieces (div_nonneg npos.le mpos.le))
  have gain : optimalConstant n-esseenConstant ≤ price/m := by
    apply (mul_le_mul_iff_right₀ npos).mp
    convert scaled using 1
    ring
  have atFloor := div_le_div_of_nonneg_left price0 m₀pos order
  unfold smoothingUpper
  push_cast
  change _ ≤ (40974/100000:ℝ)+price/m₀
  linarith only [gain,atFloor,esseen_enclosure.2]

end Sharp.UniformTail
#print axioms Sharp.UniformTail.smoothing_upper
