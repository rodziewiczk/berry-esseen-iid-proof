module

public import UniformTail.OuterRows.Row227
public import UniformTail.OuterRows.Row228
public import UniformTail.OuterRows.Row229
public import UniformTail.OuterRows.Row230
public import UniformTail.OuterRows.Row231
public import UniformTail.OuterRows.Row232
public import UniformTail.OuterRows.Row233
public import UniformTail.OuterRows.Row234
public import UniformTail.OuterRows.Row235
public import UniformTail.OuterRows.Row236
public import UniformTail.OuterRows.Row237
public import UniformTail.OuterRows.Row238
public import UniformTail.OuterRows.Row239
public import UniformTail.OuterRows.Row240
public import UniformTail.OuterRows.Row241
public import UniformTail.OuterRows.Row242

public section
namespace Sharp.UniformTail.OuterRows

theorem from227 {n : ℕ} (lo : 227 ≤ n) (hi : n ≤ 242) : outerRow n := by
  interval_cases n
  · exact row227
  · exact row228
  · exact row229
  · exact row230
  · exact row231
  · exact row232
  · exact row233
  · exact row234
  · exact row235
  · exact row236
  · exact row237
  · exact row238
  · exact row239
  · exact row240
  · exact row241
  · exact row242

end Sharp.UniformTail.OuterRows
