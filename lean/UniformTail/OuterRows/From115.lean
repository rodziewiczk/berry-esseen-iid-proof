module

public import UniformTail.OuterRows.Row115
public import UniformTail.OuterRows.Row116
public import UniformTail.OuterRows.Row117
public import UniformTail.OuterRows.Row118
public import UniformTail.OuterRows.Row119
public import UniformTail.OuterRows.Row120
public import UniformTail.OuterRows.Row121
public import UniformTail.OuterRows.Row122
public import UniformTail.OuterRows.Row123
public import UniformTail.OuterRows.Row124
public import UniformTail.OuterRows.Row125
public import UniformTail.OuterRows.Row126
public import UniformTail.OuterRows.Row127
public import UniformTail.OuterRows.Row128
public import UniformTail.OuterRows.Row129
public import UniformTail.OuterRows.Row130

public section
namespace Sharp.UniformTail.OuterRows

theorem from115 {n : ℕ} (lo : 115 ≤ n) (hi : n ≤ 130) : outerRow n := by
  interval_cases n
  · exact row115
  · exact row116
  · exact row117
  · exact row118
  · exact row119
  · exact row120
  · exact row121
  · exact row122
  · exact row123
  · exact row124
  · exact row125
  · exact row126
  · exact row127
  · exact row128
  · exact row129
  · exact row130

end Sharp.UniformTail.OuterRows
