module

public import UniformTail.OuterRows.Row163
public import UniformTail.OuterRows.Row164
public import UniformTail.OuterRows.Row165
public import UniformTail.OuterRows.Row166
public import UniformTail.OuterRows.Row167
public import UniformTail.OuterRows.Row168
public import UniformTail.OuterRows.Row169
public import UniformTail.OuterRows.Row170
public import UniformTail.OuterRows.Row171
public import UniformTail.OuterRows.Row172
public import UniformTail.OuterRows.Row173
public import UniformTail.OuterRows.Row174
public import UniformTail.OuterRows.Row175
public import UniformTail.OuterRows.Row176
public import UniformTail.OuterRows.Row177
public import UniformTail.OuterRows.Row178

public section
namespace Sharp.UniformTail.OuterRows

theorem from163 {n : ℕ} (lo : 163 ≤ n) (hi : n ≤ 178) : outerRow n := by
  interval_cases n
  · exact row163
  · exact row164
  · exact row165
  · exact row166
  · exact row167
  · exact row168
  · exact row169
  · exact row170
  · exact row171
  · exact row172
  · exact row173
  · exact row174
  · exact row175
  · exact row176
  · exact row177
  · exact row178

end Sharp.UniformTail.OuterRows
