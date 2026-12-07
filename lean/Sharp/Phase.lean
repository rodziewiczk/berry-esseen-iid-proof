module

public import Sharp.Quartic

/-! On one closed phase interval the same majorant and the same moment credit must
work at zero noise and at every variance, skew and normalization endpoint. -/

@[expose] public section
namespace Sharp

structure Vertex where
  amount : ℚ
  variance : ℚ
  skewEndpoint : ℚ
  unitPrice : ℚ

structure Cluster where
  amount : ℚ
  varianceLo : ℚ
  varianceHi : ℚ
  skewLo : ℚ
  skewHi : ℚ
  priceLo : ℚ
  priceHi : ℚ

def Cluster.vertices (c : Cluster) : List Vertex :=
  [⟨c.amount,c.varianceLo,c.skewLo,c.priceLo⟩, ⟨c.amount,c.varianceHi,c.skewLo,c.priceLo⟩,
   ⟨c.amount,c.varianceLo,c.skewHi,c.priceHi⟩, ⟨c.amount,c.varianceHi,c.skewHi,c.priceHi⟩]

structure Phase where
  left : ℚ
  right : ℚ
  gain₀ : ℚ
  gain₁ : ℚ
  gain₂ : ℚ
  credit : ℚ
  majorant : Quartic ℚ
  lowerCluster : Cluster
  upperCluster : Cluster

namespace Phase

def vertices (s : Phase) : List Vertex :=
  ⟨0,0,0,0⟩ :: (s.lowerCluster.vertices ++ s.upperCluster.vertices)

def allowance (s : Phase) (y : ℝ) : ℝ :=
  s.gain₀ + y * (s.gain₁ + y * s.gain₂) + s.credit

/-- Expected value of P(y+Z) from the second, third and fourth moments of a centered Z. -/
def momentCost (p : Quartic ℝ) (y second third fourth : ℝ) : ℝ :=
  p.eval y + second * (p.c₂ + 3*p.c₃*y + 6*p.c₄*y^2) +
    third * (p.c₃ + 4*p.c₄*y) + fourth*p.c₄

/-- Allowance less the quartic's cost, its signed normalization price, and
the stipulated margin per unit of noise. The zero vertex requires a weak inequality. -/
def difference (s : Phase) (v : Vertex) : Quartic ℚ :=
  let p := s.majorant
  let t := v.variance
  let x := v.skewEndpoint
  ⟨s.gain₀ + s.credit - v.amount*(v.unitPrice + 1/10000) -
      (p.c₀ + t*(p.c₂ + p.c₃*x + p.c₄*(x^2 + 3*t))),
    s.gain₁ - (p.c₁ + t*(3*p.c₃ + 4*p.c₄*x)), s.gain₂ - (p.c₂ + 6*t*p.c₄), -p.c₃, -p.c₄⟩

def check (s : Phase) : Bool :=
  decide (0 ≤ s.majorant.c₄ ∧ 0 < s.lowerCluster.amount ∧ 0 < s.upperCluster.amount) &&
    s.vertices.all (fun v => (s.difference v).nonnegativeOn s.left s.right)

theorem vertex_bound {s : Phase} (hs : s.check = true)
    {y : ℝ} (hy : y ∈ Set.Icc (s.left : ℝ) s.right) {v : Vertex} (hv : v ∈ s.vertices) :
    let t : ℝ := v.variance
    let x : ℝ := v.skewEndpoint
    momentCost s.majorant.real y t (t*x) (t*x^2 + 3*t^2) +
      v.amount * ((v.unitPrice : ℝ) + 1/10000) ≤ s.allowance y := by
  obtain ⟨_, hall⟩ := Bool.and_eq_true_iff.mp hs
  have h := Quartic.nonnegativeOn_sound (List.all_eq_true.mp hall v hv) hy
  simp only [difference, Quartic.real, Quartic.eval] at h
  push_cast at h
  dsimp [momentCost, Quartic.real, Quartic.eval, allowance]
  linarith only [h]

end Phase

/-- Every entry keeps the exporter's original header alongside its witness. -/
structure VerifiedPhaseBatch where
  rows : List (String × Phase)
  checked : ∀ record ∈ rows, record.2.check = true

theorem VerifiedPhaseBatch.all_checked (batches : List VerifiedPhaseBatch)
    {entry : String × Phase} (h : entry ∈ batches.flatMap VerifiedPhaseBatch.rows) :
    entry.2.check = true := by
  obtain ⟨batch,_,hr⟩ := List.mem_flatMap.mp h
  exact batch.checked entry hr

end Sharp
