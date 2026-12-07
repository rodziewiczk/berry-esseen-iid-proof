module

public import Sharp.CountLeafPrices

/-! Appendix D stores nonnegative prices. Consequently a single lower bound
on sqrt(n) times the binomial mass suffices for every n above the floor N.
Each price is paired with the skew endpoint that generated it. -/

@[expose] public section
noncomputable section
open Set
namespace Sharp.UniformTail

def priceCheck (z : Cluster) (scale : RationalRange) (mass G K D : ℚ) (N : ℕ) : Bool :=
  decide (0 ≤ z.priceLo ∧ 0 ≤ z.priceHi ∧ 0 ≤ mass) &&
    z.checkPrices scale ⟨mass,mass⟩ G K D N

theorem price_sound {N n : ℕ} (hn : N ≤ n) {z : Cluster} {scale : RationalRange}
    {m G K D : ℚ} (test : priceCheck z scale m G K D N)
    {S M t : ℝ} (hs : scale.Contains S) (hm : (m:ℝ) ≤ M) (ht : t ∈ Icc (0:ℝ) 1) :
    (G:ℝ)-S*((K:ℝ)+(D:ℝ)*z.skewAt t) ≤ n*M*z.priceAt t := by
  obtain ⟨nonneg,coefs⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨lo,hi,positive⟩ := of_decide_eq_true nonneg
  have point : (RationalRange.mk m m).Contains (m:ℝ) := ⟨le_rfl,le_rfl⟩
  have price := Cluster.prices_sound coefs hs point ht
  have a : (0:ℝ) ≤ z.priceLo := by exact_mod_cast lo
  have b : (0:ℝ) ≤ z.priceHi := by exact_mod_cast hi
  have c : (0:ℝ) ≤ m := by exact_mod_cast positive
  have weighted : 0 ≤ z.priceAt t := add_nonneg
    (mul_nonneg (sub_nonneg.mpr ht.2) a) (mul_nonneg ht.1 b)
  exact price.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (by exact_mod_cast hn : (N:ℝ) ≤ n) hm c (Nat.cast_nonneg n)) weighted)

end Sharp.UniformTail
#print axioms Sharp.UniformTail.price_sound
