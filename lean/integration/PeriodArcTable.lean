module

public import Sharp.FourierTailPrices

/-! The three integrals below depend only on the fourth moment rounded
up to the next sixteenth. Their Taylor sums are identical every time
that value occurs, even across different probability strips. -/

@[expose] public section
namespace Sharp.HighFrequency

structure ArcTable (n : ℕ := 15) where
  fourth : ℚ
  oneHalf : Option ℚ
  two : Option ℚ
  twoHalf : Option ℚ

variable {n : ℕ}

def ArcTable.check (a : ArcTable n) : Bool :=
  decide (firstArcAt n a.fourth (3/2) = a.oneHalf ∧ firstArcAt n a.fourth 2 = a.two ∧
    firstArcAt n a.fourth (5/2) = a.twoHalf)

def refineWithArc (n : ℕ) (alpha second gap previous stop : ℚ) : Option ℚ → ℚ
  | none => previous
  | some price => min previous (price+up (periodsFromAt n alpha second gap stop) (10^9))

def ArcTable.price (a : ArcTable n) (alpha second gap fourth : ℚ) : ℚ :=
  let direct := periodsFromAt n alpha second gap LowFrequency.cutoff
  let one := refineWithArc n alpha second gap direct (3/2) a.oneHalf
  let two := refineWithArc n alpha second gap one 2 a.two
  up (refineWithArc n alpha second gap two (5/2) a.twoHalf) (10^9) + gaussianAt n fourth

theorem ArcTable.exact {a : ArcTable n} (verified : a.check) (alpha second gap fourth : ℚ)
    (same : up fourth 16 = a.fourth) : wholePeriodsAt n alpha second gap fourth = a.price alpha second gap fourth := by
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true verified
  simp only [wholePeriodsAt,List.foldl_cons,List.foldl_nil,refinePeriodPriceAt,same,h₁,h₂,h₃,ArcTable.price]
  rfl

end Sharp.HighFrequency
