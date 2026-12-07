module

public import UniformTail.Cell
public import UniformTail.WeightedCost
public import UniformTail.NormalIncrement

/-! The same geometric comparisons apply to all four staircase polynomials.
A phase credit is kept explicit for the measured-third-moment variant. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory BerryEsseen Sharp.IidCounts
namespace Sharp.UniformTail.Cell

structure Geometry (b : Cell) : Prop where
  floor : 2 ≤ b.floor
  domain : b.domain.check b.floor
  noise : 0 ≤ b.domain.noise
  mass : b.massCertificate.check
  density : b.densityCell.check
  incoming : b.window.check
  profile : b.profile.check
  weights : weightsCheck b.floor b.domain b.phase b.witness
  support : supportCheck b.domain b.witness
  phase : phaseCheck b.phase b.domain b.witness
  gain : b.gainCheck
  polynomial : b.witness.check

theorem jump {b : Cell} (valid : b.Geometry)
    {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {n k : ℕ} (hn : b.floor ≤ n) {H u : ℝ} (box : b.domain.Realizes n P H)
    (hu : b.phase.Contains u) (coord : (k:ℝ)+u = n*p P+H/gap P) :
    let s := b.witness
    let l := s.lowerCluster
    let r := s.upperCluster
    let c : ℝ := b.domain.separation
    let L := lowerAmountAt n P
    let U := upperAmountAt n P
    let m₀ := conditionalMoment (lowerNoise P (gap P)) c
    let m₁ := conditionalMoment (upperNoise P (gap P)) c
    let d := (k:ℝ)-(n:ℝ)*p P
    let F := ∑ j ∈ Finset.range (k+1), binomialMass n j (p P)
    let M := binomialMass n k (p P)
    ∃ tl ∈ Icc (0:ℝ) 1, ∃ tu ∈ Icc (0:ℝ) 1,
      m₀ 3 = m₀ 2*l.skewAt tl ∧ m₁ 3 = m₁ 2*r.skewAt tu ∧
      closedCDF (normalizedSumLaw P n) (H/Real.sqrt n) - gaussianCDF (H/Real.sqrt n) +
        M*(L*l.priceAt tl+U*r.priceAt tu+(L+U)/10000-s.credit) ≤
        F - gaussianCDF (d/Real.sqrt ((n:ℝ)*totalVariance P)) := by
  intro s l r c L U m₀ m₁ d F M
  have floor := valid.floor
  have pos : 0 < b.floor := by omega
  have npos := pos.trans_le hn
  have off := displacement_contains valid.domain hn valid.noise law box hu coord
  have ⟨hk,hkn,_⟩ := b.massCertificate.sound valid.mass hn box.mass off
  have ⟨tl,htl,tu,htu,skl,sku,cost⟩ := weighted_cost valid.weights valid.support
    valid.phase valid.polynomial hn hkn.le law box hu off
  refine ⟨tl,htl,tu,htu,skl,sku,?_⟩
  have ⟨_,_,_,vlow,order,_,_⟩ := physical_variances pos hn law box
  have prob := law.real_positive_weight_mem_Ioo
  change p P ∈ Ioo (0:ℝ) 1 at prob
  have wp := (mul_pos prob.1 (sub_pos.mpr prob.2)).trans_le order
  have bound := b.densityCell.sound valid.density valid.mass hn box.mass hu off (sub_nonneg.mpr order) box.total
  have gain := gain_le valid.gain hu bound
  rw [← increment_per_mass hk hkn prob.1 prob.2 wp] at gain
  have piPos : 0 < M := by
    have := Nat.cast_pos (α:=ℝ).mpr (Nat.choose_pos hkn.le)
    have := prob.1
    have := sub_pos.mpr prob.2
    dsimp only [M,binomialMass]
    positivity
  have shift := (le_div_iff₀ piPos).mp gain
  have hz := gaussian_coordinate law (n := n) (k := k) npos coord
  have raw_arg : H/Real.sqrt n = (d+u)/Real.sqrt ((n:ℝ)*totalVariance P) := by
    rw [hz];congr 1;dsimp only [d];ring
  change _ ≤ gaussianCDF ((d+u)/Real.sqrt ((n:ℝ)*totalVariance P)) -
    gaussianCDF (d/Real.sqrt ((n:ℝ)*totalVariance P)) at shift
  rw [← raw_arg] at shift
  obtain ⟨a₀,a₁,_,_,width,left,right⟩ := box.support
  have hc : 0 < c := (Rat.cast_pos (K:=ℝ)).mpr (of_decide_eq_true valid.phase).1
  have cdf := profile_at_jump law valid.incoming hn npos hkn.le box.mass off.1 hc coord
    (left.mono (fun _ hx => hx.1)) (right.mono (fun _ hx => hx.1)) (by linarith only [width])
    (left.mono (fun _ hx => hx.2.trans (le_max_left _ (b.domain.outwardRight:ℝ))))
    (right.mono (fun _ hx => hx.2.trans (le_max_right (b.domain.outwardLeft:ℝ) _)))
    (cuts := b.profile.cuts) valid.profile
  change _ - F ≤ M*_ at cdf
  have paid := mul_le_mul_of_nonneg_left cost piPos.le
  dsimp only [s,l,r,c,L,U,m₀,m₁,d,F,M,profile] at cdf shift paid ⊢
  linarith only [cdf,shift,paid]

end Sharp.UniformTail.Cell
#print axioms Sharp.UniformTail.Cell.jump
