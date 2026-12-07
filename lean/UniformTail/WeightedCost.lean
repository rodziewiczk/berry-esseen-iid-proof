module

public import UniformTail.SkewSupport

/-! Convex interpolation on the variance triangle gives two witnesses for
the conditional third moments. Their prices and the positive noise margin
are kept together, so both can be reused in the Gaussian comparison. -/

@[expose] public section
noncomputable section
open Set MeasureTheory BerryEsseen Sharp.IidCounts
namespace Sharp.UniformTail

def phaseCheck (z : RationalRange) (d : CountDomain) (s : Phase) : Bool :=
  decide (0 < d.separation ∧ s.left*d.separation ≤ -z.hi ∧ -z.lo ≤ s.right*d.separation)

theorem phase_mem {z : RationalRange} {d : CountDomain} {s : Phase}
    (checked : phaseCheck z d s) {u : ℝ} (hu : z.Contains u) :
    -u/(d.separation:ℝ) ∈ Icc (s.left:ℝ) s.right := by
  obtain ⟨pos,lo,hi⟩ := of_decide_eq_true checked
  have hc : (0:ℝ) < d.separation := by exact_mod_cast pos
  have l := (Rat.cast_le (K:=ℝ)).mpr lo
  have h := (Rat.cast_le (K:=ℝ)).mpr hi
  push_cast at l h
  exact ⟨(le_div_iff₀ hc).mpr (l.trans (neg_le_neg hu.2)),
    (div_le_iff₀ hc).mpr ((neg_le_neg hu.1).trans h)⟩

theorem weighted_cost {N n k : ℕ} {d : CountDomain} {z : RationalRange} {s : Phase}
    (weights : weightsCheck N d z s) (support : supportCheck d s) (phase : phaseCheck z d s)
    (test : s.check) (hn : N ≤ n) (hk : k ≤ n)
    {P : ProbabilityMeasure ℝ} {H u : ℝ} (law : StandardizedLaw P) (box : d.Realizes n P H)
    (hu : z.Contains u) (delta : (displacement d z).Contains ((k:ℝ)-(n:ℝ)*p P)) :
    let c : ℝ := d.separation
    let l := s.lowerCluster
    let r := s.upperCluster
    let m₀ := conditionalMoment (lowerNoise P (gap P)) c
    let m₁ := conditionalMoment (upperNoise P (gap P)) c
    let m := scaledMoment P n k c
    let L := lowerAmountAt n P
    let U := upperAmountAt n P
    ∃ tl ∈ Icc (0:ℝ) 1, ∃ tu ∈ Icc (0:ℝ) 1,
      m₀ 3 = m₀ 2*l.skewAt tl ∧ m₁ 3 = m₁ 2*r.skewAt tu ∧
      Phase.momentCost s.majorant.real (-u/c) (m 2) (m 3) (m 4) +
        (L*l.priceAt tl+U*r.priceAt tu) + (L+U)/10000 ≤ s.allowance (-u/c) := by
  intro c l r m₀ m₁ m L U
  obtain ⟨first,_⟩ := Bool.and_eq_true_iff.mp weights
  obtain ⟨bounds,_⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨_,_,_,el,eu⟩ := of_decide_eq_true bounds
  obtain ⟨sep,ll,uu,_⟩ := of_decide_eq_true support
  have hc : 0 < c := (Rat.cast_pos (K:=ℝ)).mpr sep
  have al : (0:ℝ) < d.lowerNoise := (Rat.cast_pos (K:=ℝ)).mpr box.intercepts.1
  have au : (0:ℝ) < d.upperNoise := (Rat.cast_pos (K:=ℝ)).mpr box.intercepts.2
  have prob := law.real_positive_weight_mem_Ioo
  change p P ∈ Ioo (0:ℝ) 1 at prob
  have positiveL : 0 ≤ L := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr prob.2.le))
    (integral_nonneg (fun x => sq_nonneg x))
  have positiveU : 0 ≤ U := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) prob.1.le)
    (integral_nonneg (fun x => sq_nonneg x))
  obtain ⟨_,_,_,_,_,left,right⟩ := box.support
  have skew := support_sound support box
  obtain ⟨tl,htl,tu,htu,skl,sku,ms,mt,mf⟩ := actual_moment_segments law hk hc l r
    (left.mono (fun _ hx => hx.2.trans (le_max_left _ (d.outwardRight:ℝ))))
    (right.mono (fun _ hx => hx.2.trans (le_max_right (d.outwardLeft:ℝ) _)))
    ll uu skew.1 skew.2
  obtain ⟨lv,uv⟩ := weights_sound weights hn hk law box.mass delta
  obtain ⟨vl,hvl,leq⟩ := exists_weighted_interpolation lv.1 lv.2
  obtain ⟨vu,hvu,ueq⟩ := exists_weighted_interpolation uv.1 uv.2
  change ((n-k:ℕ):ℝ)*m₀ 2 = (L/d.lowerNoise)*l.varianceAt vl at leq
  change (k:ℝ)*m₁ 2 = (U/d.upperNoise)*r.varianceAt vu at ueq
  rw [leq,ueq] at ms mt mf
  have cost := Phase.two_cluster_bound test (phase_mem phase hu)
    (div_nonneg positiveL al.le) (div_nonneg positiveU au.le) box.triangle
    hvl hvu htl htu ms mt mf le_rfl
  refine ⟨tl,htl,tu,htu,skl,sku,?_⟩
  simpa only [el,eu,div_mul_cancel₀ _ al.ne',div_mul_cancel₀ _ au.ne'] using cost

end Sharp.UniformTail
#print axioms Sharp.UniformTail.weighted_cost
