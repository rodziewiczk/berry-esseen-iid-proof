module

public import UniformTail.OuterRows.Row259
public import UniformTail.OuterRows.Row260
public import UniformTail.OuterRows.Row261
public import UniformTail.OuterRows.Row262
public import UniformTail.OuterRows.Row263
public import UniformTail.OuterRows.Row264
public import UniformTail.OuterRows.Row265
public import UniformTail.OuterRows.Row266
public import UniformTail.OuterRows.Row267
public import UniformTail.OuterRows.Row268
public import UniformTail.OuterRows.Row269
public import UniformTail.OuterRows.Row270
public import UniformTail.OuterRows.Row271
public import UniformTail.OuterRows.Row272
public import UniformTail.OuterRows.Row273
public import UniformTail.OuterRows.Row274

public section
namespace Sharp.UniformTail.OuterRows

theorem from259 {n : ℕ} (lo : 259 ≤ n) (hi : n ≤ 274) : outerRow n := by
  interval_cases n
  · exact row259
  · exact row260
  · exact row261
  · exact row262
  · exact row263
  · exact row264
  · exact row265
  · exact row266
  · exact row267
  · exact row268
  · exact row269
  · exact row270
  · exact row271
  · exact row272
  · exact row273
  · exact row274

end Sharp.UniformTail.OuterRows
