module

public import Sharp.PhysicalCountDomain
public import Sharp.FixedJump

/-! The two physical variance amounts are measured before conditioning on
the binomial count. At count k their multipliers change from n(1-p)
and np to n-k and k. Comparing the positive denominators at the two
ends of the probability interval suffices for every p in that interval.
-/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set Sharp.IidCounts
namespace Sharp

def Cluster.checkCountWeight (z : Cluster) (w : RationalRange) (k : ℕ) (c : ℚ) (n : ℕ) : Bool :=
  decide (0 < w.lo ∧ 0 < c ∧ 0 < z.amount ∧ 0 ≤ z.varianceLo ∧ 0 ≤ z.varianceHi ∧
    (n*w.hi*c^2)*z.varianceLo ≤ k*z.amount ∧ k*z.amount ≤ (n*w.lo*c^2)*z.varianceHi)

theorem Cluster.countWeight_sound {n : ℕ} {z : Cluster} {w : RationalRange} {k : ℕ} {c : ℚ}
    (checked : z.checkCountWeight w k c n) {p : ℝ} (prob : w.Contains p) (ν : Measure ℝ) :
    (k:ℝ)*conditionalMoment ν c 2 ∈ Icc
      ((n*p*second ν/(z.amount:ℝ))*z.varianceLo) ((n*p*second ν/(z.amount:ℝ))*z.varianceHi) := by
  obtain ⟨_,pos,amount,vl,vu,lo,hi⟩ := of_decide_eq_true checked
  have ha : (0:ℝ) < z.amount := by exact_mod_cast amount
  have hc : (0:ℝ) < (c:ℝ)^2 := sq_pos_of_pos (by exact_mod_cast pos)
  have L := (Rat.cast_le (K:=ℝ)).mpr lo
  have U := (Rat.cast_le (K:=ℝ)).mpr hi
  push_cast at L U
  have a := mul_le_mul_of_nonneg_right prob.2 (mul_nonneg hc.le ((Rat.cast_nonneg (K:=ℝ)).mpr vl))
  have b := mul_le_mul_of_nonneg_right prob.1 (mul_nonneg hc.le ((Rat.cast_nonneg (K:=ℝ)).mpr vu))
  have l : n*p*(z.varianceLo:ℝ)/(z.amount:ℝ) ≤ k/(c:ℝ)^2 :=
    (div_le_div_iff₀ ha hc).mpr (by linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) n),L])
  have h : (k:ℝ)/(c:ℝ)^2 ≤ n*p*(z.varianceHi:ℝ)/(z.amount:ℝ) :=
    (div_le_div_iff₀ hc ha).mpr (by linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) n),U])
  have s : 0 ≤ second ν := integral_nonneg fun x => sq_nonneg x
  rw [conditionalMoment_div]
  change _ ≤ (k:ℝ)*(second ν/(c:ℝ)^2) ∧ (k:ℝ)*(second ν/(c:ℝ)^2) ≤ _
  constructor
  · convert mul_le_mul_of_nonneg_right l s using 1 <;> ring
  · convert mul_le_mul_of_nonneg_right h s using 1 <;> ring

def RationalRange.complement (w : RationalRange) : RationalRange := ⟨1-w.hi,1-w.lo⟩

theorem RationalRange.complement_mem {w : RationalRange} {p : ℝ} (h : w.Contains p) :
    w.complement.Contains (1-p) := by
  change ((1-w.hi:ℚ):ℝ) ≤ 1-p ∧ 1-p ≤ ((1-w.lo:ℚ):ℝ)
  push_cast
  exact ⟨sub_le_sub_left h.2 _,sub_le_sub_left h.1 _⟩

def CountRectangle.checkNoise (r : CountRectangle) (d : CountDomain) (n : ℕ) : Bool :=
  let l := r.witness.val.lowerCluster
  let v := r.witness.val.upperCluster
  let c := d.separation
  l.checkCountWeight r.probability.complement (n-r.count) c n &&
    v.checkCountWeight r.probability r.count c n &&
    decide (l.amount = d.lowerNoise ∧ v.amount = d.upperNoise ∧ l.skewLo ≤ l.skewHi ∧ v.skewLo ≤ v.skewHi ∧
      l.skewLo*c ≤ -d.outwardLeft ∧ 1-c ≤ l.skewHi*c ∧ v.skewLo*c ≤ c-1 ∧ d.outwardRight ≤ v.skewHi*c)

theorem CountRectangle.skew_support {n : ℕ} {r : CountRectangle} {d : CountDomain} (test : r.checkNoise d n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (h : d.Realizes n P H) :
    let c : ℝ := d.separation
    let s := r.witness.val
    (∀ᵐ x ∂lowerNoise P (gap P), x/c ∈ Icc (s.lowerCluster.skewLo:ℝ) s.lowerCluster.skewHi) ∧
    (∀ᵐ x ∂upperNoise P (gap P), x/c ∈ Icc (s.upperCluster.skewLo:ℝ) s.upperCluster.skewHi) := by
  intro c s
  obtain ⟨both,e⟩ := Bool.and_eq_true_iff.mp test
  have pos := (of_decide_eq_true (Bool.and_eq_true_iff.mp both).2).2.1
  have hc : 0 < c := (Rat.cast_pos (K:=ℝ)).mpr pos
  obtain ⟨_,_,_,_,xl,xh,yl,yh⟩ := of_decide_eq_true e
  obtain ⟨a,b,ha,hb,width,hneg,hpos⟩ := h.support
  have L := (Rat.cast_le (K:=ℝ)).mpr xl
  have T := (Rat.cast_le (K:=ℝ)).mpr xh
  have U := (Rat.cast_le (K:=ℝ)).mpr yl
  have V := (Rat.cast_le (K:=ℝ)).mpr yh
  push_cast at L T U V
  constructor
  · filter_upwards [hneg] with x hx
    exact ⟨(le_div_iff₀ hc).mpr (L.trans (abs_le.mp hx.2).1),
      (div_le_iff₀ hc).mpr (hx.1.trans ((by linarith only [hb,width] : a ≤ 1-(d.separation:ℝ)).trans T))⟩
  · filter_upwards [hpos] with x hx
    exact ⟨(le_div_iff₀ hc).mpr (U.trans ((by linarith only [ha,width] : (d.separation:ℝ)-1 ≤ -b).trans hx.1)),
      (div_le_iff₀ hc).mpr ((abs_le.mp hx.2).2.trans V)⟩

end Sharp
