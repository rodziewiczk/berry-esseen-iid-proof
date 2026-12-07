module

public import UniformTail.OuterRows.Row211
public import UniformTail.OuterRows.Row212
public import UniformTail.OuterRows.Row213
public import UniformTail.OuterRows.Row214
public import UniformTail.OuterRows.Row215
public import UniformTail.OuterRows.Row216
public import UniformTail.OuterRows.Row217
public import UniformTail.OuterRows.Row218
public import UniformTail.OuterRows.Row219
public import UniformTail.OuterRows.Row220
public import UniformTail.OuterRows.Row221
public import UniformTail.OuterRows.Row222
public import UniformTail.OuterRows.Row223
public import UniformTail.OuterRows.Row224
public import UniformTail.OuterRows.Row225
public import UniformTail.OuterRows.Row226

public section
namespace Sharp.UniformTail.OuterRows

theorem from211 {n : ℕ} (lo : 211 ≤ n) (hi : n ≤ 226) : outerRow n := by
  interval_cases n
  · exact row211
  · exact row212
  · exact row213
  · exact row214
  · exact row215
  · exact row216
  · exact row217
  · exact row218
  · exact row219
  · exact row220
  · exact row221
  · exact row222
  · exact row223
  · exact row224
  · exact row225
  · exact row226

end Sharp.UniformTail.OuterRows
