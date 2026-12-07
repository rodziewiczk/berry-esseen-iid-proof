module

public import Sharp.CountLeafTransport

/-! Enclose the two coefficients multiplying a sign's third moment and
its reference mass. Checking each endpoint with its own sign retains
negative prices in the interpolation. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set Sharp.IidCounts
namespace Sharp

def CountRectangle.scaledMass (r : CountRectangle) (n : ℕ) : RationalRange :=
  ⟨RationalRoot.lower n*(r.massRangeAt n).lo,RationalRoot.upper n*(r.massRangeAt n).hi⟩

theorem CountRectangle.scaledMass_sound {n : ℕ} {r : CountRectangle} {p : ℝ} (mass : (r.massRangeAt n).Contains (binomialMass n r.count p))
    (pos : 0 < (r.massRangeAt n).lo) : (r.scaledMass n).Contains (Real.sqrt n*binomialMass n r.count p) := by
  have root := RationalRoot.real_bounds (x := n) (Nat.cast_nonneg n)
  push_cast at root
  have m : (0:ℝ) < (r.massRangeAt n).lo := by exact_mod_cast pos
  have root0 : (0:ℝ) ≤ RationalRoot.lower n := by exact_mod_cast (RationalRoot.brackets (x := n) (Nat.cast_nonneg n)).1
  change ((RationalRoot.lower n*(r.massRangeAt n).lo:ℚ):ℝ) ≤ _ ∧ _ ≤ ((RationalRoot.upper n*(r.massRangeAt n).hi:ℚ):ℝ)
  push_cast
  exact ⟨mul_le_mul root.1 mass.1 m.le (Real.sqrt_nonneg _),
    mul_le_mul root.2 mass.2 (m.le.trans mass.1) (root0.trans (root.1.trans root.2))⟩

def scaleRange (v w : ℚ) : RationalRange :=
  ⟨(40972/100000)/(w*RationalRoot.upper w),(40974/100000)/(v*RationalRoot.lower v)⟩

theorem scaleRange_sound {v w : ℚ} {t : ℝ} (hv : 0 < v) (root : 0 < RationalRoot.lower v)
    (h : t ∈ Icc (v:ℝ) w) : (scaleRange v w).Contains (esseenConstant/(Real.sqrt t)^3) := by
  have vp : (0:ℝ) < v := by exact_mod_cast hv
  have tp := vp.trans_le h.1
  have wp := tp.trans_le h.2
  have wq : 0 ≤ w := by exact_mod_cast wp.le
  have rl : (0:ℝ) < RationalRoot.lower v := by exact_mod_cast root
  have lo := (RationalRoot.real_bounds hv.le).1.trans (Real.sqrt_le_sqrt h.1)
  have hi := (Real.sqrt_le_sqrt h.2).trans (RationalRoot.real_bounds wq).2
  have d₀ := mul_le_mul h.1 lo rl.le tp.le
  have d₁ := mul_le_mul h.2 hi (Real.sqrt_nonneg _) wp.le
  have cube : (Real.sqrt t)^3 = t*Real.sqrt t := by rw [pow_succ,Real.sq_sqrt tp.le]
  change (((40972/100000)/(w*RationalRoot.upper w):ℚ):ℝ) ≤ _ ∧ _ ≤ (((40974/100000)/(v*RationalRoot.lower v):ℚ):ℝ)
  push_cast
  rw [cube]
  have he : 0 ≤ esseenConstant := (by norm_num : (0:ℝ) ≤ 40972/100000).trans esseen_enclosure.1
  exact ⟨div_le_div₀ he esseen_enclosure.1 (mul_pos tp (Real.sqrt_pos.mpr tp)) d₁,
    div_le_div₀ (by norm_num) esseen_enclosure.2 (mul_pos vp rl) d₀⟩

def checkPriceEndpoint (scale mass : RationalRange) (G cube price : ℚ) (n : ℕ) : Bool :=
  decide (G-min (scale.lo*cube) (scale.hi*cube) ≤ n*(if price < 0 then mass.hi else mass.lo)*price)

theorem checkPriceEndpoint_sound {n : ℕ} {scale mass : RationalRange} {G cube price : ℚ}
    (test : checkPriceEndpoint scale mass G cube price n) {S M : ℝ} (hs : scale.Contains S) (hm : mass.Contains M) :
    (G:ℝ)-S*cube ≤ n*M*price := by
  have cap := (Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true test)
  have raw : min ((scale.lo:ℝ)*cube) ((scale.hi:ℝ)*cube) ≤ S*cube := by
    rcases le_total (0:ℝ) (cube:ℝ) with pos | neg
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hs.1 pos)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hs.2 neg)
  by_cases neg : price < 0
  · rw [ite_eq_left neg] at cap
    push_cast at cap
    have cmp := mul_le_mul_of_nonpos_right hm.2 ((Rat.cast_nonpos (K:=ℝ)).mpr neg.le)
    linarith only [raw,cap,mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg (α:=ℝ) n)]
  · rw [ite_eq_right neg] at cap
    push_cast at cap
    have cmp := mul_le_mul_of_nonneg_right hm.1 ((Rat.cast_nonneg (K:=ℝ)).mpr (le_of_not_gt neg))
    linarith only [raw,cap,mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg (α:=ℝ) n)]

def Cluster.checkPrices (z : Cluster) (scale mass : RationalRange) (G K D : ℚ) (n : ℕ) : Bool :=
  checkPriceEndpoint scale mass G (K+D*z.skewLo) z.priceLo n &&
    checkPriceEndpoint scale mass G (K+D*z.skewHi) z.priceHi n

theorem Cluster.prices_sound {n : ℕ} {z : Cluster} {scale mass : RationalRange} {G K D : ℚ}
    (test : z.checkPrices scale mass G K D n) {S M t : ℝ} (hs : scale.Contains S) (hm : mass.Contains M)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (G:ℝ)-S*((K:ℝ)+(D:ℝ)*z.skewAt t) ≤ n*M*z.priceAt t := by
  obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp test
  have L := checkPriceEndpoint_sound l hs hm
  have U := checkPriceEndpoint_sound h hs hm
  push_cast at L U
  unfold Cluster.skewAt Cluster.priceAt interpolate
  linarith only [mul_le_mul_of_nonneg_left L (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left U ht.1]

end Sharp
