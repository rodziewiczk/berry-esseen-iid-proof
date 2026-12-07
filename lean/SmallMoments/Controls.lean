module

public import SmallMoments.Terminal
public import SmallMoments.CompactWindow

/-! A finite sequence of certified CDF upper bounds.
Only the latest staircase is needed when another draw is added. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace Sharp.SmallMoments
open BerryEsseen

def Controls (box : Box) (d c : ℤ) (m : ℕ) (U : ℤ → ℤ) : Prop :=
  ∀ (P : ProbabilityMeasure ℝ), StandardizedLaw P →
    box.contains (∫ x : ℝ, x^3 ∂(P:Measure ℝ)) (thirdAbsoluteMoment P) →
    ∀ i, chargedCDF P (cdfUnits c) m (threshold i d) ≤ cdfUnits (U i)

namespace Controls

theorem initial (box : Box) {d c : ℤ} (hd : 0 < d) : Controls box d c 0 start :=
  fun P _ _ => start_sound P c hd

theorem advance {box : Box} {d c : ℤ} {m fuel : ℕ} {prev : ℤ → ℤ}
    (prior : Controls box d c m prev) (hd : 0 < d) (hc : 0 ≤ c) (g : Staircase)
    (passed : g.pass (pointPass box prev m fuel c d) = true) :
    Controls box d c (m+1) (fun i => g.lookup i (cap (m+1) c box.rLo)) :=
  fun P hp moments => step hp box moments.1 moments.2 prev hc hd
    (prior P hp moments) g passed

theorem compare {box : Box} {d c : ℤ} (q : Target) (v : q.valid = true)
    (hd : 0 < d) (g : Staircase)
    (prior : Controls box d c q.n (fun i => g.lookup i (cap q.n c box.rLo)))
    (passed : q.finalPass g box d c = true) : q.holdsOn box :=
  fun P hp moments t _ _ =>
    Compact.bounds_of_spans q v hp box moments.2 _ hd (prior P hp moments)
      (q.windows g d) passed t

end Controls
end Sharp.SmallMoments
