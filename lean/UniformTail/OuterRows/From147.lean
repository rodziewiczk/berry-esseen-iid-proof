module

public import UniformTail.OuterRows.Row147
public import UniformTail.OuterRows.Row148
public import UniformTail.OuterRows.Row149
public import UniformTail.OuterRows.Row150
public import UniformTail.OuterRows.Row151
public import UniformTail.OuterRows.Row152
public import UniformTail.OuterRows.Row153
public import UniformTail.OuterRows.Row154
public import UniformTail.OuterRows.Row155
public import UniformTail.OuterRows.Row156
public import UniformTail.OuterRows.Row157
public import UniformTail.OuterRows.Row158
public import UniformTail.OuterRows.Row159
public import UniformTail.OuterRows.Row160
public import UniformTail.OuterRows.Row161
public import UniformTail.OuterRows.Row162

public section
namespace Sharp.UniformTail.OuterRows

theorem from147 {n : ℕ} (lo : 147 ≤ n) (hi : n ≤ 162) : outerRow n := by
  interval_cases n
  · exact row147
  · exact row148
  · exact row149
  · exact row150
  · exact row151
  · exact row152
  · exact row153
  · exact row154
  · exact row155
  · exact row156
  · exact row157
  · exact row158
  · exact row159
  · exact row160
  · exact row161
  · exact row162

end Sharp.UniformTail.OuterRows
