module

public import UniformTail.OuterRows.Row51
public import UniformTail.OuterRows.Row52
public import UniformTail.OuterRows.Row53
public import UniformTail.OuterRows.Row54
public import UniformTail.OuterRows.Row55
public import UniformTail.OuterRows.Row56
public import UniformTail.OuterRows.Row57
public import UniformTail.OuterRows.Row58
public import UniformTail.OuterRows.Row59
public import UniformTail.OuterRows.Row60
public import UniformTail.OuterRows.Row61
public import UniformTail.OuterRows.Row62
public import UniformTail.OuterRows.Row63
public import UniformTail.OuterRows.Row64
public import UniformTail.OuterRows.Row65
public import UniformTail.OuterRows.Row66

public section
namespace Sharp.UniformTail.OuterRows

theorem from51 {n : ℕ} (lo : 51 ≤ n) (hi : n ≤ 66) : outerRow n := by
  interval_cases n
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66

end Sharp.UniformTail.OuterRows
