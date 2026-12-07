module

public import UniformTail.OuterRows.Row99
public import UniformTail.OuterRows.Row100
public import UniformTail.OuterRows.Row101
public import UniformTail.OuterRows.Row102
public import UniformTail.OuterRows.Row103
public import UniformTail.OuterRows.Row104
public import UniformTail.OuterRows.Row105
public import UniformTail.OuterRows.Row106
public import UniformTail.OuterRows.Row107
public import UniformTail.OuterRows.Row108
public import UniformTail.OuterRows.Row109
public import UniformTail.OuterRows.Row110
public import UniformTail.OuterRows.Row111
public import UniformTail.OuterRows.Row112
public import UniformTail.OuterRows.Row113
public import UniformTail.OuterRows.Row114

public section
namespace Sharp.UniformTail.OuterRows

theorem from99 {n : ℕ} (lo : 99 ≤ n) (hi : n ≤ 114) : outerRow n := by
  interval_cases n
  · exact row99
  · exact row100
  · exact row101
  · exact row102
  · exact row103
  · exact row104
  · exact row105
  · exact row106
  · exact row107
  · exact row108
  · exact row109
  · exact row110
  · exact row111
  · exact row112
  · exact row113
  · exact row114

end Sharp.UniformTail.OuterRows
