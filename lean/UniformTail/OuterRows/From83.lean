module

public import UniformTail.OuterRows.Row83
public import UniformTail.OuterRows.Row84
public import UniformTail.OuterRows.Row85
public import UniformTail.OuterRows.Row86
public import UniformTail.OuterRows.Row87
public import UniformTail.OuterRows.Row88
public import UniformTail.OuterRows.Row89
public import UniformTail.OuterRows.Row90
public import UniformTail.OuterRows.Row91
public import UniformTail.OuterRows.Row92
public import UniformTail.OuterRows.Row93
public import UniformTail.OuterRows.Row94
public import UniformTail.OuterRows.Row95
public import UniformTail.OuterRows.Row96
public import UniformTail.OuterRows.Row97
public import UniformTail.OuterRows.Row98

public section
namespace Sharp.UniformTail.OuterRows

theorem from83 {n : ℕ} (lo : 83 ≤ n) (hi : n ≤ 98) : outerRow n := by
  interval_cases n
  · exact row83
  · exact row84
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92
  · exact row93
  · exact row94
  · exact row95
  · exact row96
  · exact row97
  · exact row98

end Sharp.UniformTail.OuterRows
