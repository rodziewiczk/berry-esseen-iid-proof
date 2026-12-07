module

public import integration.BinaryClusterPrice

/-! The two prices returned by the inner loop of clusters.acquire.
All quantities used to form them are rational bounds on the same law. -/

@[expose] public section
open BerryEsseen MeasureTheory Set
namespace Sharp.ClusterSide

structure SideLimit where
  edge : ℚ
  mean : ℚ
  radius : ℚ

def SideLimit.raw (s : SideLimit) (d : ℚ) := d*(s.edge+2*s.mean)+6*s.edge

structure Prices where
  strip : RationalRange
  meanFloor : ℚ
  lower : SideLimit
  upper : SideLimit

def dNeg := sigmaLower+1
def dPos := sigmaLower-1

def Prices.move (c : Prices) := 6*c.meanFloor*(c.lower.edge+c.upper.edge)
def Prices.base (c : Prices) := min (binaryLower c.strip) (min (c.lower.raw dNeg) (c.upper.raw dPos)/3)
def Prices.negRaw (c : Prices) := c.lower.raw dNeg-3*c.base/2
def Prices.posRaw (c : Prices) := c.upper.raw dPos-3*c.base/2
def Prices.negative (c : Prices) := c.negRaw+
  Displacement.price c.move (1-c.strip.lo) (c.lower.radius-c.lower.mean) dNeg
def Prices.positive (c : Prices) := c.posRaw+
  Displacement.price c.move c.strip.hi (c.upper.radius-c.upper.mean) dPos

def Prices.guard (c : Prices) : Bool :=
  decide (0 ≤ c.lower.edge ∧ 0 ≤ c.upper.edge ∧ 0 ≤ c.lower.mean ∧ 0 ≤ c.upper.mean ∧
    c.lower.mean ≤ c.lower.radius ∧ c.upper.mean ≤ c.upper.radius ∧ 0 ≤ c.meanFloor ∧ 0 ≤ c.base)

structure Prices.Contains (c : Prices) (P : ProbabilityMeasure ℝ) (g : BoundedSupportGap P) : Prop where
  mass : c.strip.Contains ((P:Measure ℝ).real (Ioi 0))
  mean : (c.meanFloor:ℝ) ≤ halfAbsMean P
  left : (c.lower.edge:ℝ) ≤ -g.left
  right : (c.upper.edge:ℝ) ≤ g.right
  negMean : (c.lower.mean:ℝ) ≤ negSignMeanMag P
  posMean : (c.upper.mean:ℝ) ≤ posSignMeanMag P
  radii : SignRadii P c.lower.radius c.upper.radius

private theorem sign_support {P : ProbabilityMeasure ℝ} (g : BoundedSupportGap P) (hl : g.left < 0)
    (hr : 0 < g.right) {L R : ℚ} (radii : SignRadii P L R) :
    (∀ᵐ x ∂(μ P false), -g.left ≤ |x| ∧ |x| ≤ (L:ℝ)) ∧
    (∀ᵐ x ∂(μ P true), g.right ≤ |x| ∧ |x| ≤ (R:ℝ)) := by
  have zero : (P:Measure ℝ) (Ioo (-(-g.left)) g.right) = 0 := by simpa only [neg_neg] using g.measure_gap
  have gap := measure_Ioo_eq_zero_iff_ae_le_or_ge.mp zero
  simp only [neg_neg] at gap
  constructor
  · simp only [μ,region,Bool.false_eq_true,ite_false,ae_restrict_iff' measurableSet_Ioi.compl]
    filter_upwards [gap,radii.negative] with x side cap hx
    have nonpos : x ≤ 0 := not_lt.mp hx
    have left := side.resolve_right (not_le.mpr (nonpos.trans_lt hr))
    exact ⟨by rw [abs_of_nonpos nonpos]; exact neg_le_neg left,cap (left.trans_lt hl)⟩
  · simp only [μ,region,ite_true,ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [gap,radii.positive] with x side cap hx
    have pos := mem_Ioi.mp hx
    exact ⟨by rw [abs_of_pos pos]; exact side.resolve_left (not_le.mpr (hl.trans pos)),cap pos⟩

private theorem side_raw {P : ProbabilityMeasure ℝ} {b : Bool} {s : SideLimit} {d : ℚ}
    {edge σ : ℝ} (edgeLo : (s.edge:ℝ) ≤ edge) (meanLo : (s.mean:ℝ) ≤ center P b)
    (e0 : 0 ≤ s.edge) (m0 : 0 ≤ s.mean) (d0 : 0 ≤ d) (dd : (d:ℝ) ≤ σ) :
    (s.raw d:ℝ) ≤ coefficient P b edge σ := by
  have a : (0:ℝ) ≤ ↑s.edge := by exact_mod_cast e0
  have z : (0:ℝ) ≤ ↑s.mean := by exact_mod_cast m0
  have cost := mul_le_mul dd (show (s.edge:ℝ)+2*s.mean ≤ edge+2*center P b by linarith)
    (by linarith : 0 ≤ (s.edge:ℝ)+2*s.mean) ((by exact_mod_cast d0 : (0:ℝ) ≤ ↑d).trans dd)
  unfold SideLimit.raw coefficient; push_cast
  linarith only [cost,edgeLo]

structure Prices.Paid (c : Prices) (P : ProbabilityMeasure ℝ) (g : BoundedSupportGap P) : Prop where
  movement : 6*halfAbsMean P*(-g.left+g.right)*(negCentralInward P (-g.left)+posCentralInward P g.right)+
    (c.negRaw:ℝ)*negCondVariance P+(c.posRaw:ℝ)*posCondVariance P ≤ supportGapDefect P-(c.base:ℝ)
  variances : (c.negative:ℝ)*negCondVariance P+(c.positive:ℝ)*posCondVariance P ≤
    supportGapDefect P-(c.base:ℝ)

theorem Prices.sound {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (g : BoundedSupportGap P)
    (hl : g.left < 0) (hr : 0 < g.right) {c : Prices} (h : c.Contains P g) (checks : c.guard) :
    c.Paid P g := by
  obtain ⟨le0,re0,lm0,rm0,lr,rr,m0,b0⟩ := of_decide_eq_true checks
  obtain ⟨left,right⟩ := sign_support g hl hr h.radii
  obtain ⟨dn,dp,_,_,_,_,_,_,_⟩ := law.supportGapDefect_ge_joint_and_simultaneous g hl hr
  have ln := side law false (show -g.left ≤ center P false by exact sub_nonneg.mp dn)
    (show (c.lower.radius:ℝ)-center P false ≤ ↑(c.lower.radius-c.lower.mean) by
      push_cast; exact sub_le_sub_left h.negMean _) left
  have rp := side law true (show g.right ≤ center P true by exact sub_nonneg.mp dp)
    (show (c.upper.radius:ℝ)-center P true ≤ ↑(c.upper.radius-c.upper.mean) by
      push_cast; exact sub_le_sub_left h.posMean _) right
  have p := law.real_positive_weight_mem_Ioo
  have hn : (μ P false).real univ = 1-(P:Measure ℝ).real (Ioi 0) := by
    change ((P:Measure ℝ).restrict (Ioi 0)ᶜ).real univ = _
    rw [measureReal_def,Measure.restrict_apply_univ,← measureReal_def,measureReal_compl measurableSet_Ioi,probReal_univ]
  have hp : (μ P true).real univ = (P:Measure ℝ).real (Ioi 0) := by
    simp only [μ,region,ite_true,measureReal_def,Measure.restrict_apply_univ]
  have nprob : 0 < 1-c.strip.lo := by
    apply sub_pos.mpr; exact_mod_cast h.mass.1.trans_lt p.2
  have pprob : 0 < c.strip.hi := by exact_mod_cast p.1.trans_le h.mass.2
  have k0 : 0 ≤ c.move := by unfold Prices.move; positivity
  have d₀ : 0 < dNeg ∧ 0 < dPos := by norm_num [dNeg,dPos,sigmaLower]
  have nd : (dNeg:ℝ) ≤ Real.sqrt 10+1 := by simpa [dNeg] using add_le_add_right sigma_bounds.1 1
  have pd : (dPos:ℝ) ≤ Real.sqrt 10-1 := by simpa [dPos] using sub_le_sub_right sigma_bounds.1 1
  have nprice := ln.price_sound nprob (by rw [hn,Rat.cast_sub,Rat.cast_one]; linarith only [h.mass.1])
    k0 (sub_nonneg.mpr lr) d₀.1
  have pprice := rp.price_sound pprob (hp.le.trans h.mass.2) k0 (sub_nonneg.mpr rr) d₀.2
  have floor := (binaryLower_sound h.mass p).2
  rw [← probMeasure_coe_eq_measureReal] at floor
  have base := tangent_price law (by exact_mod_cast b0 : (0:ℝ) ≤ c.base)
    (((Rat.cast_le (K:=ℝ)).mpr (min_le_left _ _)).trans floor)
  have total := law.posCondVariance_add_negCondVariance
  have rawL := side_raw (b:=false) h.left h.negMean le0 lm0 d₀.1.le nd
  have rawR := side_raw (b:=true) h.right h.posMean re0 rm0 d₀.2.le pd
  have k : (c.move:ℝ) ≤ 6*halfAbsMean P*(-g.left+g.right) := by
    unfold move; push_cast
    have a : (0:ℝ) ≤ (c.lower.edge:ℝ)+(c.upper.edge:ℝ) := by exact_mod_cast add_nonneg le0 re0
    nlinarith only [mul_le_mul h.mean (add_le_add h.left h.right) a law.halfAbsMean_pos.le]
  have paid := common_cost law g hl hr left right
  have nV := mul_le_mul_of_nonneg_right rawL (negCondVariance_nonneg P)
  have pV := mul_le_mul_of_nonneg_right rawR (posCondVariance_nonneg P)
  have nJ := mul_le_mul_of_nonneg_right nd ln.cubic
  have pJ := mul_le_mul_of_nonneg_right pd rp.cubic
  have inward := mul_le_mul_of_nonneg_right k (add_nonneg dn dp)
  have adjusted : 6*halfAbsMean P*(-g.left+g.right)*(negCentralInward P (-g.left)+posCentralInward P g.right)+
      (c.negRaw:ℝ)*negCondVariance P+(c.posRaw:ℝ)*posCondVariance P+
      (dNeg:ℝ)*cubic P false (-g.left)+(dPos:ℝ)*cubic P true g.right ≤ supportGapDefect P-(c.base:ℝ) := by
    dsimp only at paid
    unfold negRaw posRaw; push_cast
    nlinarith only [paid,nV,pV,nJ,pJ,base,congrArg (fun x : ℝ => (c.base:ℝ)*x) total]
  have n0 := mul_nonneg (by exact_mod_cast d₀.1.le : (0:ℝ) ≤ dNeg) ln.cubic
  have p0 := mul_nonneg (by exact_mod_cast d₀.2.le : (0:ℝ) ≤ dPos) rp.cubic
  refine ⟨by linarith only [adjusted,n0,p0],?_⟩
  unfold negative positive; push_cast only [Rat.cast_add]
  change _ ≤ (c.move:ℝ)*negCentralInward P (-g.left)+(dNeg:ℝ)*cubic P false (-g.left) at nprice
  change _ ≤ (c.move:ℝ)*posCentralInward P g.right+(dPos:ℝ)*cubic P true g.right at pprice
  simp only [variance, Bool.false_eq_true, ite_false, ite_true] at nprice pprice
  linear_combination adjusted + nprice + pprice + inward

end Sharp.ClusterSide
