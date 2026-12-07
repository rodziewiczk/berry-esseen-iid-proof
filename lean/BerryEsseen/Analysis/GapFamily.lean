module

public import BerryEsseen.Analysis.GapPotentialAndCentralRect
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Gap families without a finite-index restriction

The earlier finite-family estimates apply to each finite restriction of this
structure. Summability and bounds for the resulting infinite sums are proved
separately; no convergence is part of the input data.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BerryEsseen

/-- Pairwise disjoint open intervals carrying no mass of one common law.
Degenerate intervals are permitted and contribute zero to every gap charge. -/
structure GapFamily (P : ProbabilityMeasure ℝ) (ι : Type*) where
  u : ι → ℝ
  v : ι → ℝ
  le : ∀ i, u i ≤ v i
  pairwise_disjoint : Pairwise fun i j => Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))
  support_gap : ∀ i, (P : Measure ℝ) (Set.Ioo (u i) (v i)) = 0

/-- Restriction to an arbitrary finite set of gap indices. -/
def GapFamily.toFinite {P : ProbabilityMeasure ℝ} {ι : Type*}
    (G : GapFamily P ι) (s : Finset ι) : FiniteGapFamily P s where
  u i := G.u i
  v i := G.v i
  le i := G.le i
  pairwise_disjoint := fun _ _ h => G.pairwise_disjoint (fun h' => h (Subtype.ext h'))
  support_gap i := G.support_gap i

/-- The constant interior zero-bias density on a gap. -/
def GapFamily.tau {P : ProbabilityMeasure ℝ} {ι : Type*}
    (G : GapFamily P ι) (i : ι) : ℝ := zeroBiasDensity P (G.v i)

def GapFamily.charge {P : ProbabilityMeasure ℝ} {ι : Type*}
    (G : GapFamily P ι) (i : ι) : ℝ := G.tau i * (G.v i - G.u i) ^ 2

def GapFamily.charge1 {P : ProbabilityMeasure ℝ} {ι : Type*}
    (G : GapFamily P ι) (i : ι) : ℝ :=
  G.tau i * ∫ t in G.u i..G.v i, (t - G.u i) * t

def GapFamily.charge2 {P : ProbabilityMeasure ℝ} {ι : Type*}
    (G : GapFamily P ι) (i : ι) : ℝ :=
  G.tau i * ∫ t in G.u i..G.v i, (t - G.u i) * t * |t|

/-- The actual sum of quadratic gap charges. Its summability is proved later. -/
def GapFamily.J {P : ProbabilityMeasure ℝ} {ι : Type*} (G : GapFamily P ι) : ℝ :=
  ∑' i, G.charge i

def GapFamily.J1 {P : ProbabilityMeasure ℝ} {ι : Type*} (G : GapFamily P ι) : ℝ :=
  ∑' i, G.charge1 i

def GapFamily.J2 {P : ProbabilityMeasure ℝ} {ι : Type*} (G : GapFamily P ι) : ℝ :=
  ∑' i, G.charge2 i

/-- The manuscript's defect for this actual law and this gap family. -/
def GapFamily.defect {P : ProbabilityMeasure ℝ} {ι : Type*} (G : GapFamily P ι) : ℝ :=
  (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * G.J

end BerryEsseen
