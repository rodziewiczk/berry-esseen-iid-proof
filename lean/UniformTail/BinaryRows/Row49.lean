module

public import BerryEsseen.Certificates.BinaryEndpointCover

@[expose] public section
namespace Sharp.UniformTail.BinaryRows
open BerryEsseen.BinaryGrid

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem row49 : rowCheckAt 4097 49 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  have range := List.mem_range.mp hk
  norm_num only [Nat.reduceAdd] at range
  interval_cases k <;> (as_aux_lemma => decide +kernel)

end Sharp.UniformTail.BinaryRows
