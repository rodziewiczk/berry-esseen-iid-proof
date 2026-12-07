module

public import UniformTail.OuterRows.Row243
public import UniformTail.OuterRows.Row244
public import UniformTail.OuterRows.Row245
public import UniformTail.OuterRows.Row246
public import UniformTail.OuterRows.Row247
public import UniformTail.OuterRows.Row248
public import UniformTail.OuterRows.Row249
public import UniformTail.OuterRows.Row250
public import UniformTail.OuterRows.Row251
public import UniformTail.OuterRows.Row252
public import UniformTail.OuterRows.Row253
public import UniformTail.OuterRows.Row254
public import UniformTail.OuterRows.Row255
public import UniformTail.OuterRows.Row256
public import UniformTail.OuterRows.Row257
public import UniformTail.OuterRows.Row258

public section
namespace Sharp.UniformTail.OuterRows

theorem from243 {n : ℕ} (lo : 243 ≤ n) (hi : n ≤ 258) : outerRow n := by
  interval_cases n
  · exact row243
  · exact row244
  · exact row245
  · exact row246
  · exact row247
  · exact row248
  · exact row249
  · exact row250
  · exact row251
  · exact row252
  · exact row253
  · exact row254
  · exact row255
  · exact row256
  · exact row257
  · exact row258

end Sharp.UniformTail.OuterRows
