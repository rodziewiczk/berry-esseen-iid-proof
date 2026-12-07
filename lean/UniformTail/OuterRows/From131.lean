module

public import UniformTail.OuterRows.Row131
public import UniformTail.OuterRows.Row132
public import UniformTail.OuterRows.Row133
public import UniformTail.OuterRows.Row134
public import UniformTail.OuterRows.Row135
public import UniformTail.OuterRows.Row136
public import UniformTail.OuterRows.Row137
public import UniformTail.OuterRows.Row138
public import UniformTail.OuterRows.Row139
public import UniformTail.OuterRows.Row140
public import UniformTail.OuterRows.Row141
public import UniformTail.OuterRows.Row142
public import UniformTail.OuterRows.Row143
public import UniformTail.OuterRows.Row144
public import UniformTail.OuterRows.Row145
public import UniformTail.OuterRows.Row146

public section
namespace Sharp.UniformTail.OuterRows

theorem from131 {n : ℕ} (lo : 131 ≤ n) (hi : n ≤ 146) : outerRow n := by
  interval_cases n
  · exact row131
  · exact row132
  · exact row133
  · exact row134
  · exact row135
  · exact row136
  · exact row137
  · exact row138
  · exact row139
  · exact row140
  · exact row141
  · exact row142
  · exact row143
  · exact row144
  · exact row145
  · exact row146

end Sharp.UniformTail.OuterRows
