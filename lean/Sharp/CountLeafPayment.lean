module

public import Sharp.CountLeafPrices

/-! Pay the signed change in the Gaussian reference using the very same
two skew parameters as the staircase. A cell can instead use a verified
lower bound for its measured third absolute moment over the whole triangle. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set Sharp.IidCounts
namespace Sharp

def CountRectangle.cubeLoss (r : CountRectangle) (d : CountDomain) (n : ℕ) : ℚ :=
  let v := r.variance.lo
  3*(1-2*v)*d.noise/(8*n*v)

def CountRectangle.cubeBase (r : CountRectangle) (d : CountDomain) (positive : Bool) (n : ℕ) : ℚ :=
  let p := if positive then 1-r.probability.hi else r.probability.lo
  3*p-3*(1-2*r.variance.lo)/2-r.cubeLoss d n

def CountRectangle.priceCheck (r : CountRectangle) (d : CountDomain) (G : ℚ) (n : ℕ) : Bool :=
  let scale := scaleRange r.variance.lo (r.varianceMaxWithNoise d n)
  let s := r.witness.val
  let cubic := s.credit = 0
  let excess := d.momentFloor-(1-2*r.variance.lo)/RationalRoot.lower r.variance.lo
  decide (0 < r.variance.lo ∧ 0 < RationalRoot.lower r.variance.lo ∧ 0 < (r.massRangeAt n).lo ∧
      0 ≤ s.credit ∧ (cubic ∨ s.credit*(r.scaledMass n).hi ≤ (40972/100000)*excess)) &&
    s.lowerCluster.checkPrices scale (r.scaledMass n) G (if cubic then r.cubeBase d false n else 0)
      (if cubic then -d.separation else 0) n &&
    s.upperCluster.checkPrices scale (r.scaledMass n) G (if cubic then r.cubeBase d true n else 0)
      (if cubic then d.separation else 0) n

private theorem measured_excess {v ρ CE : ℝ} {a root floor credit high : ℚ}
    {M : ℝ} (low : (a:ℝ) ≤ v) (rr : (root:ℝ) ≤ Real.sqrt v) (rp : 0 < root)
    (small : v ≤ 1/2) (rho : (floor:ℝ) ≤ ρ) (enclosure : 40972/100000 ≤ CE)
    (m0 : 0 ≤ M) (mh : M ≤ (high:ℝ)) (cr : 0 ≤ credit)
    (valid : credit*high ≤ (40972/100000)*(floor-(1-2*a)/root)) :
    (credit:ℝ)*M ≤ CE*(ρ-bernoulliMoment v) := by
  have rootPos : (0:ℝ) < root := by exact_mod_cast rp
  have b : bernoulliMoment v ≤ (1-2*(a:ℝ))/(root:ℝ) :=
    div_le_div₀ (by linarith only [low,small]) (by linarith only [low]) rootPos rr
  have amount := mul_le_mul_of_nonneg_left mh ((Rat.cast_nonneg (K:=ℝ)).mpr cr)
  have price := (Rat.cast_le (K:=ℝ)).mpr valid
  push_cast at price
  have first : (credit:ℝ)*M ≤ (40972/100000)*(ρ-bernoulliMoment v) := by
    linarith only [amount,price,b,rho]
  have positiveExcess : 0 ≤ ρ-bernoulliMoment v := by
    linarith only [mul_nonneg ((Rat.cast_nonneg (K:=ℝ)).mpr cr) m0,first]
  exact first.trans (mul_le_mul_of_nonneg_right enclosure positiveExcess)

/-- Multiply the third-moment estimate by C_E / w^(3/2), keeping the
two endpoint prices attached to their own variance amounts. -/
private theorem cubic_payment {G S n M L U B₀ B₁ price₀ price₁ CE E w : ℝ}
    (pos : 0 < n) (nonneg : 0 ≤ S) (l : 0 ≤ L) (u : 0 ≤ U)
    (scale : S*w = CE) (actual : (L*B₀+U*B₁)/n ≤ E*w)
    (left : G-S*B₀ ≤ n*M*price₀) (right : G-S*B₁ ≤ n*M*price₁) :
    G*(L+U) ≤ n*CE*E+n*M*(L*price₀+U*price₁) := by
  have paid := mul_le_mul_of_nonneg_left ((div_le_iff₀ pos).mp actual) nonneg
  have join : S*(E*w*n) = n*CE*E := by rw [← scale]; ring
  rw [join] at paid
  linarith only [paid,mul_le_mul_of_nonneg_left left l,mul_le_mul_of_nonneg_left right u]

theorem CountRectangle.payment {n : ℕ} (hn : 0 < (n : ℝ)) {r : CountRectangle} {d : CountDomain} {G : ℚ}
    (test : r.priceCheck d G n) {P : ProbabilityMeasure ℝ} {H : ℝ} (law : StandardizedLaw P)
    (h : d.Realizes n P H) (hp : r.probability.Contains (p P))
    (mass : (r.massRangeAt n).Contains (binomialMass n r.count (p P))) (sep : 0 < d.separation)
    {tl tu : ℝ} (htl : tl ∈ Icc (0:ℝ) 1) (htu : tu ∈ Icc (0:ℝ) 1) :
    let c : ℝ := d.separation
    let s := r.witness.val
    let l := s.lowerCluster
    let u := s.upperCluster
    let m₀ := conditionalMoment (lowerNoise P (gap P)) c
    let m₁ := conditionalMoment (upperNoise P (gap P)) c
    let M := Real.sqrt n*binomialMass n r.count (p P)
    let E := thirdAbsoluteMoment P-bernoulliMoment (p P*(1-p P))
    m₀ 3 = m₀ 2*l.skewAt tl → m₁ 3 = m₁ 2*u.skewAt tu →
    (G:ℝ)*(lowerAmountAt n P+upperAmountAt n P) + n*M*s.credit ≤
      n*esseenConstant*E + n*M*(lowerAmountAt n P*l.priceAt tl+upperAmountAt n P*u.priceAt tu) := by
  intro c s l u m₀ m₁ M E skew₀ skew₁
  obtain ⟨parts,upper⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨data,lower⟩ := Bool.and_eq_true_iff.mp parts
  obtain ⟨vp,root,mp,cr,waiver⟩ := of_decide_eq_true data
  obtain ⟨vmin,vt,tw,eq⟩ := r.physical_variances hn law h hp
  have vr : (0:ℝ) < r.variance.lo := by exact_mod_cast vp
  let v := p P*(1-p P)
  let w := totalVariance P
  let S := esseenConstant/(Real.sqrt w)^3
  have wpos : 0 < w := (vr.trans_le vmin).trans_le vt
  have scale := scaleRange_sound vp root ⟨vmin.trans vt,tw⟩
  have massBand := r.scaledMass_sound mass mp
  have left := Cluster.prices_sound lower scale massBand htl
  have right := Cluster.prices_sound upper scale massBand htu
  have prob := law.real_positive_weight_mem_Ioo
  change p P ∈ Ioo (0:ℝ) 1 at prob
  have L : 0 ≤ lowerAmountAt n P := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr prob.2.le))
    (integral_nonneg fun x => sq_nonneg x)
  have U : 0 ≤ upperAmountAt n P := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) prob.1.le) (integral_nonneg fun x => sq_nonneg x)
  have Epos : 0 ≤ esseenConstant := (by norm_num : (0:ℝ) ≤ 40972/100000).trans esseen_enclosure.1
  have Spos : 0 ≤ S := div_nonneg Epos (pow_nonneg (Real.sqrt_nonneg _) _)
  by_cases zero : s.credit = 0
  · have zz : r.witness.val.credit = 0 := zero
    simp only [zz,ite_true,Rat.cast_neg] at left right
    have hc : 0 < c := (Rat.cast_pos (K:=ℝ)).mpr sep
    have limit : lowerAmountAt n P+upperAmountAt n P ≤ (d.noise:ℝ) := by
      rw [← (eq_div_iff hn.ne').mp eq, mul_comm]
      exact h.total
    have price := physical_third_moment_charge law (n := n) hn vr vmin limit
      (conditional_skew hc skew₀) (conditional_skew hc skew₁)
    let B₀ := 3*p P-c*l.skewAt tl-3*(1-2*v)/2-(r.cubeLoss d n:ℝ)
    let B₁ := 3*(1-p P)+c*u.skewAt tu-3*(1-2*v)/2-(r.cubeLoss d n:ℝ)
    have bl : (r.cubeBase d false n:ℝ)-c*l.skewAt tl ≤ B₀ := by
      unfold CountRectangle.cubeBase B₀
      push_cast
      linarith only [hp.1,vmin]
    have bu : (r.cubeBase d true n:ℝ)+c*u.skewAt tu ≤ B₁ := by
      unfold CountRectangle.cubeBase B₁
      simp only [ite_true]
      push_cast
      linarith only [hp.2,vmin]
    have el : (G:ℝ)-S*B₀ ≤ n*M*l.priceAt tl :=
      (sub_le_sub_left (mul_le_mul_of_nonneg_left bl Spos) _).trans (by simpa only [neg_mul,← sub_eq_add_neg] using left)
    have eu : (G:ℝ)-S*B₁ ≤ n*M*u.priceAt tu :=
      (sub_le_sub_left (mul_le_mul_of_nonneg_left bu Spos) _).trans right
    have actual : (lowerAmountAt n P*B₀+upperAmountAt n P*B₁)/n ≤ E*(Real.sqrt w)^3 := by
      simp only [B₀,B₁,CountRectangle.cubeLoss,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast]
      exact price
    have paid := cubic_payment hn
      Spos L U (div_mul_cancel₀ _ (pow_ne_zero 3 (Real.sqrt_pos.mpr wpos).ne')) actual el eu
    simpa only [zero,Rat.cast_zero,mul_zero,add_zero] using paid
  · have zz : r.witness.val.credit ≠ 0 := zero
    simp only [ite_eq_right zz,Rat.cast_zero,zero_mul,add_zero,mul_zero,sub_zero] at left right
    have rr := (RationalRoot.real_bounds vp.le).1.trans (Real.sqrt_le_sqrt vmin)
    have M0 : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (((Rat.cast_pos (K:=ℝ)).mpr mp).le.trans mass.1)
    have half : p P*(1-p P) ≤ 1/2 := by nlinarith only [sq_nonneg (p P-1/2)]
    have paid := measured_excess vmin rr root half
      h.rho esseen_enclosure.1 M0 massBand.2 cr (waiver.resolve_left zero)
    change (s.credit:ℝ)*M ≤ esseenConstant*E at paid
    change (G:ℝ) ≤ n*M*l.priceAt tl at left
    change (G:ℝ) ≤ n*M*u.priceAt tu at right
    linarith only [mul_le_mul_of_nonneg_left paid hn.le,mul_le_mul_of_nonneg_left left L,mul_le_mul_of_nonneg_left right U]

end Sharp
