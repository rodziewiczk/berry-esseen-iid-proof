module

public import UniformTail.OuterRows.Row179
public import UniformTail.OuterRows.Row180
public import UniformTail.OuterRows.Row181
public import UniformTail.OuterRows.Row182
public import UniformTail.OuterRows.Row183
public import UniformTail.OuterRows.Row184
public import UniformTail.OuterRows.Row185
public import UniformTail.OuterRows.Row186
public import UniformTail.OuterRows.Row187
public import UniformTail.OuterRows.Row188
public import UniformTail.OuterRows.Row189
public import UniformTail.OuterRows.Row190
public import UniformTail.OuterRows.Row191
public import UniformTail.OuterRows.Row192
public import UniformTail.OuterRows.Row193
public import UniformTail.OuterRows.Row194

public section
namespace Sharp.UniformTail.OuterRows

theorem from179 {n : ℕ} (lo : 179 ≤ n) (hi : n ≤ 194) : outerRow n := by
  interval_cases n
  · exact row179
  · exact row180
  · exact row181
  · exact row182
  · exact row183
  · exact row184
  · exact row185
  · exact row186
  · exact row187
  · exact row188
  · exact row189
  · exact row190
  · exact row191
  · exact row192
  · exact row193
  · exact row194

end Sharp.UniformTail.OuterRows
