module

public import Sharp.VarianceTriangle
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin

/-! Each conditional law contributes a variance and a skew parameter. Their
product weights the four corners of that cluster's rectangle. The two
cluster weights share one budget, leaving the rest at the zero vertex. -/

@[expose] public section
namespace Sharp

def interpolate (t low high : ℝ) : ℝ := (1-t)*low+t*high

namespace Cluster

def corner (c : Cluster) (highVariance highSkew : Bool) : Vertex :=
  ⟨c.amount, if highVariance then c.varianceHi else c.varianceLo,
    if highSkew then c.skewHi else c.skewLo, if highSkew then c.priceHi else c.priceLo⟩

def varianceAt (c : Cluster) (t : ℝ) := interpolate t c.varianceLo c.varianceHi
def skewAt (c : Cluster) (t : ℝ) := interpolate t c.skewLo c.skewHi
def squaredSkewAt (c : Cluster) (t : ℝ) := interpolate t ((c.skewLo:ℝ)^2) ((c.skewHi:ℝ)^2)
def priceAt (c : Cluster) (t : ℝ) := interpolate t c.priceLo c.priceHi

end Cluster

/-- In the fourth-moment bound the interpolation applies to the squares of
the skew endpoints. The same skew weights determine the signed cubic and
the charge, including a negative unit price. -/
theorem Phase.two_cluster_bound {s : Phase} (checked : s.check = true)
    {y : ℝ} (hy : y ∈ Set.Icc (s.left:ℝ) s.right)
    {a b vl vu tl tu : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hbudget : a+b ≤ 1)
    (hvl : vl ∈ Set.Icc (0:ℝ) 1) (hvu : vu ∈ Set.Icc (0:ℝ) 1)
    (htl : tl ∈ Set.Icc (0:ℝ) 1) (htu : tu ∈ Set.Icc (0:ℝ) 1)
    {second third fourth price : ℝ}
    (hsecond : second = a*s.lowerCluster.varianceAt vl + b*s.upperCluster.varianceAt vu)
    (hthird : third = a*s.lowerCluster.varianceAt vl*s.lowerCluster.skewAt tl +
      b*s.upperCluster.varianceAt vu*s.upperCluster.skewAt tu)
    (hfourth : fourth ≤ a*s.lowerCluster.varianceAt vl*s.lowerCluster.squaredSkewAt tl +
      b*s.upperCluster.varianceAt vu*s.upperCluster.squaredSkewAt tu + 3*second^2)
    (hprice : price ≤ a*s.lowerCluster.amount*s.lowerCluster.priceAt tl +
      b*s.upperCluster.amount*s.upperCluster.priceAt tu) :
    Phase.momentCost s.majorant.real y second third fourth + price +
      (a*s.lowerCluster.amount+b*s.upperCluster.amount)/10000 ≤ s.allowance y := by
  let l := s.lowerCluster
  let u := s.upperCluster
  let v : Fin 9 → Vertex := ![⟨0,0,0,0⟩, l.corner false false,l.corner true false,
    l.corner false true,l.corner true true,u.corner false false,u.corner true false,
    u.corner false true,u.corner true true]
  let w : Fin 9 → ℝ := ![1-a-b,a*(1-vl)*(1-tl),a*vl*(1-tl),a*(1-vl)*tl,a*vl*tl,
    b*(1-vu)*(1-tu),b*vu*(1-tu),b*(1-vu)*tu,b*vu*tu]
  have hv : ∀ i, v i ∈ s.vertices := by
    intro i; fin_cases i <;> simp [v,vertices,Cluster.vertices,Cluster.corner,l,u]
  have hw : ∀ i, 0 ≤ w i := by
    have h₀ := sub_nonneg.mpr hvl.2
    have h₁ := sub_nonneg.mpr hvu.2
    have h₂ := sub_nonneg.mpr htl.2
    have h₃ := sub_nonneg.mpr htu.2
    obtain ⟨hlv,_⟩ := hvl; obtain ⟨huv,_⟩ := hvu
    obtain ⟨hlt,_⟩ := htl; obtain ⟨hut,_⟩ := htu
    intro i; fin_cases i <;> simp [w] <;> first | positivity | linarith
  have unit : ∑ i, w i = 1 := by simp [Fin.sum_univ_succ,w]; ring
  have applyBounds := s.mixture_bound checked hy v hv w hw unit (second := second)
    (third := third) (fourth := fourth) (price := price)
  simp [Fin.sum_univ_succ,w,v,l,u,Cluster.corner] at applyBounds
  simp only [Cluster.varianceAt,Cluster.skewAt,Cluster.squaredSkewAt,Cluster.priceAt,interpolate] at *
  have result := applyBounds (by rw [hsecond]; ring) (by rw [hthird]; ring)
    (by convert hfourth using 1; ring) (by convert hprice using 1; ring)
  linarith only [result]

end Sharp
