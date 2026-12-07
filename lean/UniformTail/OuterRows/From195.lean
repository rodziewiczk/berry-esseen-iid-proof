module

public import UniformTail.OuterRows.Row195
public import UniformTail.OuterRows.Row196
public import UniformTail.OuterRows.Row197
public import UniformTail.OuterRows.Row198
public import UniformTail.OuterRows.Row199
public import UniformTail.OuterRows.Row200
public import UniformTail.OuterRows.Row201
public import UniformTail.OuterRows.Row202
public import UniformTail.OuterRows.Row203
public import UniformTail.OuterRows.Row204
public import UniformTail.OuterRows.Row205
public import UniformTail.OuterRows.Row206
public import UniformTail.OuterRows.Row207
public import UniformTail.OuterRows.Row208
public import UniformTail.OuterRows.Row209
public import UniformTail.OuterRows.Row210

public section
namespace Sharp.UniformTail.OuterRows

theorem from195 {n : ℕ} (lo : 195 ≤ n) (hi : n ≤ 210) : outerRow n := by
  interval_cases n
  · exact row195
  · exact row196
  · exact row197
  · exact row198
  · exact row199
  · exact row200
  · exact row201
  · exact row202
  · exact row203
  · exact row204
  · exact row205
  · exact row206
  · exact row207
  · exact row208
  · exact row209
  · exact row210

end Sharp.UniformTail.OuterRows
