module

public import UniformTail.OuterMeshPages

public section
namespace Sharp.UniformTail.OuterRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem row260 : outerRow 260 := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply strip_of_pages
    change ∀ b : Fin 13, page 260 3600 200 b.val
    intro b
    fin_cases b <;> (as_aux_lemma => decide +kernel)
  · exact Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel))

end Sharp.UniformTail.OuterRows
