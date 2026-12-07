module

public import UniformTail.OuterMeshPages

public section
namespace Sharp.UniformTail.OuterRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem row167 : outerRow 167 := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply strip_of_pages
    change ∀ b : Fin 32, page 167 3300 500 b.val
    intro b
    fin_cases b <;> (as_aux_lemma => decide +kernel)
  · apply Bool.or_eq_true_iff.mpr
    apply Or.inr
    apply strip_of_pages
    change ∀ b : Fin 19, page 167 4700 300 b.val
    intro b
    fin_cases b <;> (as_aux_lemma => decide +kernel)

end Sharp.UniformTail.OuterRows
