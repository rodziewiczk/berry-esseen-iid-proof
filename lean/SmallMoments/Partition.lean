module

public import SmallMoments.MomentCover

/-! A finite partition of the signed and absolute cubic moments. -/

@[expose] public section
namespace Sharp.SmallMoments

inductive Cover where
  | useBox (index : ℕ)
  | empty
  | skew (cut : ℤ) (left right : Cover)
  | moment (cut : ℤ) (left right : Cover)
  deriving Repr

namespace Cover

def check (boxes : ℕ → Box) (count : ℕ) : Cover → Box → Bool
  | .useBox i, b => decide (i < count) && b.subset (boxes i)
  | .empty, b => b.impossible
  | .skew k l r, b =>
      l.check boxes count {b with gHi:=k} && r.check boxes count {b with gLo:=k}
  | .moment k l r, b =>
      l.check boxes count {b with rHi:=k} && r.check boxes count {b with rLo:=k}

theorem sound (boxes : ℕ → Box) (count : ℕ) (tree : Cover) {b : Box} {g r : ℝ}
    (hr : 0 ≤ r) (feasible : (g^2+2)^2 ≤ r^2*(g^2+4)) (inside : b.contains g r)
    (passed : tree.check boxes count b = true) :
    ∃ i < count, (boxes i).contains g r := by
  induction tree generalizing b with
  | useBox i =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at passed
    exact ⟨i,passed.1,Box.contains_of_subset inside passed.2⟩
  | empty =>
    have h := Box.not_impossible inside hr feasible
    change b.impossible = true at passed
    simp [h] at passed
  | skew k l r' ihL ihR =>
    simp only [check,Bool.and_eq_true] at passed
    by_cases h : g ≤ momentUnits k
    · exact ihL (b:={b with gHi:=k}) ⟨⟨inside.1.1,h⟩,inside.2⟩ passed.1
    · exact ihR (b:={b with gLo:=k}) ⟨⟨le_of_not_ge h,inside.1.2⟩,inside.2⟩ passed.2
  | moment k l r' ihL ihR =>
    simp only [check,Bool.and_eq_true] at passed
    by_cases h : r ≤ momentUnits k
    · exact ihL (b:={b with rHi:=k}) ⟨inside.1,⟨inside.2.1,h⟩⟩ passed.1
    · exact ihR (b:={b with rLo:=k}) ⟨inside.1,⟨le_of_not_ge h,inside.2.2⟩⟩ passed.2

end Cover
end Sharp.SmallMoments
