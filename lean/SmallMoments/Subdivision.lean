module

public import SmallMoments.IntegerCubic

/-! A dyadic interval can be certified at once whenever its height and
its four Bernstein ordinates already suffice. The caller supplies the
precision budget, which affects success but never soundness. -/

@[expose] public section
namespace Sharp.SmallMoments.IntCubic

/-- At each left endpoint the caller gives the lower price required of
three times the scaled polynomial. -/
def covers (p : IntCubic) (scale : ℤ) (required : ℤ → ℤ) :
    ℕ → ℤ → ℤ → Bool
  | 0, l, r => decide (required l ≤ scale * p.floor3 l r)
  | fuel+1, l, r =>
      if required l ≤ scale * p.floor3 l r then true
      else
        let mid := (l+r)/2
        decide (l < mid ∧ mid < r) &&
          covers p scale required fuel l mid && covers p scale required fuel mid r

/-- Every observation in a checked interval has a certified left endpoint
strictly below it. A common endpoint always belongs to the left child. -/
theorem covers_sound (p : IntCubic) {scale : ℤ} (hs : 0 ≤ scale)
    (required : ℤ → ℤ) (fuel : ℕ) {l r : ℤ} {x : ℝ} (hx : x ∈ Set.Ioc (l:ℝ) r)
    (checked : p.covers scale required fuel l r = true) :
    ∃ i : ℤ, l ≤ i ∧ i < r ∧ (i:ℝ) < x ∧
      (required i:ℝ) ≤ scale * (3*p.eval x) := by
  have direct {l r : ℤ} (hx : x ∈ Set.Ioc (l:ℝ) r)
      (pass : required l ≤ scale * p.floor3 l r) :
      ∃ i : ℤ, l ≤ i ∧ i < r ∧ (i:ℝ) < x ∧
        (required i:ℝ) ≤ scale * (3*p.eval x) := by
    have hlr : (l:ℝ) < r := hx.1.trans_le hx.2
    refine ⟨l,le_rfl,by exact_mod_cast hlr,hx.1,?_⟩
    have priced : (required l:ℝ) ≤ scale * (p.floor3 l r:ℝ) := by exact_mod_cast pass
    exact priced.trans (mul_le_mul_of_nonneg_left (p.floor3_le l r ⟨hx.1.le,hx.2⟩)
      (by exact_mod_cast hs))
  induction fuel generalizing l r with
  | zero => exact direct hx (of_decide_eq_true checked)
  | succ fuel ih =>
    by_cases pass : required l ≤ scale * p.floor3 l r
    · exact direct hx pass
    simp only [covers, ite_eq_right pass, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨hleft,hright⟩,left⟩,right⟩ := checked
    by_cases which : x ≤ (((l+r)/2 : ℤ):ℝ)
    · obtain ⟨i,hl,hr,hi,hprice⟩ := ih ⟨hx.1,which⟩ left
      exact ⟨i,hl,hr.trans hright,hi,hprice⟩
    · obtain ⟨i,hl,hr,hi,hprice⟩ := ih ⟨lt_of_not_ge which,hx.2⟩ right
      exact ⟨i,hleft.le.trans hl,hr,hi,hprice⟩

end Sharp.SmallMoments.IntCubic
