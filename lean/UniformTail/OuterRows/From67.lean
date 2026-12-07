module

public import UniformTail.OuterRows.Row67
public import UniformTail.OuterRows.Row68
public import UniformTail.OuterRows.Row69
public import UniformTail.OuterRows.Row70
public import UniformTail.OuterRows.Row71
public import UniformTail.OuterRows.Row72
public import UniformTail.OuterRows.Row73
public import UniformTail.OuterRows.Row74
public import UniformTail.OuterRows.Row75
public import UniformTail.OuterRows.Row76
public import UniformTail.OuterRows.Row77
public import UniformTail.OuterRows.Row78
public import UniformTail.OuterRows.Row79
public import UniformTail.OuterRows.Row80
public import UniformTail.OuterRows.Row81
public import UniformTail.OuterRows.Row82

public section
namespace Sharp.UniformTail.OuterRows

theorem from67 {n : ℕ} (lo : 67 ≤ n) (hi : n ≤ 82) : outerRow n := by
  interval_cases n
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82

end Sharp.UniformTail.OuterRows
