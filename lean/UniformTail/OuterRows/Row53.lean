module

public import UniformTail.OuterMeshPages

public section
namespace Sharp.UniformTail.OuterRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem row53 : outerRow 53 := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply strip_of_pages
    change ∀ b : Fin 69, page 53 2700 1100 b.val
    intro b
    fin_cases b <;> (as_aux_lemma => decide +kernel)
  · apply Bool.or_eq_true_iff.mpr
    apply Or.inr
    apply strip_of_pages
    change ∀ b : Fin 22, page 53 4700 350 b.val
    intro b
    fin_cases b <;> (as_aux_lemma => decide +kernel)

end Sharp.UniformTail.OuterRows
