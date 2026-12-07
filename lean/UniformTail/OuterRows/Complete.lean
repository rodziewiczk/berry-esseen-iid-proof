module

public import UniformTail.OuterRows.From51
public import UniformTail.OuterRows.From67
public import UniformTail.OuterRows.From83
public import UniformTail.OuterRows.From99
public import UniformTail.OuterRows.From115
public import UniformTail.OuterRows.From131
public import UniformTail.OuterRows.From147
public import UniformTail.OuterRows.From163
public import UniformTail.OuterRows.From179
public import UniformTail.OuterRows.From195
public import UniformTail.OuterRows.From211
public import UniformTail.OuterRows.From227
public import UniformTail.OuterRows.From243
public import UniformTail.OuterRows.From259

public section
namespace Sharp.UniformTail.OuterRows

theorem checked {n : ℕ} (lo : 51 ≤ n) (hi : n ≤ 274) : outerRow n := by
  by_cases cut66 : n ≤ 66
  · exact from51 (by omega) cut66
  by_cases cut82 : n ≤ 82
  · exact from67 (by omega) cut82
  by_cases cut98 : n ≤ 98
  · exact from83 (by omega) cut98
  by_cases cut114 : n ≤ 114
  · exact from99 (by omega) cut114
  by_cases cut130 : n ≤ 130
  · exact from115 (by omega) cut130
  by_cases cut146 : n ≤ 146
  · exact from131 (by omega) cut146
  by_cases cut162 : n ≤ 162
  · exact from147 (by omega) cut162
  by_cases cut178 : n ≤ 178
  · exact from163 (by omega) cut178
  by_cases cut194 : n ≤ 194
  · exact from179 (by omega) cut194
  by_cases cut210 : n ≤ 210
  · exact from195 (by omega) cut210
  by_cases cut226 : n ≤ 226
  · exact from211 (by omega) cut226
  by_cases cut242 : n ≤ 242
  · exact from227 (by omega) cut242
  by_cases cut258 : n ≤ 258
  · exact from243 (by omega) cut258
  exact from259 (by omega) hi

end Sharp.UniformTail.OuterRows
