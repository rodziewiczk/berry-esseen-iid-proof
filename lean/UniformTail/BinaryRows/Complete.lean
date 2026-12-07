module

public import UniformTail.BinaryRows.Row19
public import UniformTail.BinaryRows.Row20
public import UniformTail.BinaryRows.Row21
public import UniformTail.BinaryRows.Row22
public import UniformTail.BinaryRows.Row23
public import UniformTail.BinaryRows.Row24
public import UniformTail.BinaryRows.Row25
public import UniformTail.BinaryRows.Row26
public import UniformTail.BinaryRows.Row27
public import UniformTail.BinaryRows.Row28
public import UniformTail.BinaryRows.Row29
public import UniformTail.BinaryRows.Row30
public import UniformTail.BinaryRows.Row31
public import UniformTail.BinaryRows.Row32
public import UniformTail.BinaryRows.Row33
public import UniformTail.BinaryRows.Row34
public import UniformTail.BinaryRows.Row35
public import UniformTail.BinaryRows.Row36
public import UniformTail.BinaryRows.Row37
public import UniformTail.BinaryRows.Row38
public import UniformTail.BinaryRows.Row39
public import UniformTail.BinaryRows.Row40
public import UniformTail.BinaryRows.Row41
public import UniformTail.BinaryRows.Row42
public import UniformTail.BinaryRows.Row43
public import UniformTail.BinaryRows.Row44
public import UniformTail.BinaryRows.Row45
public import UniformTail.BinaryRows.Row46
public import UniformTail.BinaryRows.Row47
public import UniformTail.BinaryRows.Row48
public import UniformTail.BinaryRows.Row49
public import UniformTail.BinaryRows.Row50

@[expose] public section
namespace Sharp.UniformTail.BinaryRows
open BerryEsseen.BinaryGrid

theorem checked (n : ℕ) (hl : 19 ≤ n) (hu : n ≤ 50) : rowCheckAt 4097 n = true := by
  interval_cases n
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50

end Sharp.UniformTail.BinaryRows
