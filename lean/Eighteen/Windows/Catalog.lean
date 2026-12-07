module
public import Eighteen.Windows.Band00
public import Eighteen.Windows.Band01
public import Eighteen.Windows.Band02
public import Eighteen.Windows.Band03
public import Eighteen.Windows.Band04
public import Eighteen.Windows.Band05
public import Eighteen.Windows.Band06
public import Eighteen.Windows.Band07
public import Eighteen.Windows.Band08
public import Eighteen.Windows.Band09
public import Eighteen.Windows.Band10
@[expose] public section
open Sharp.FixedIndex
open Sharp.Fifteen (WindowRow)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Sharp.Eighteen.Windows
def allRows : List Window := [band00,band01,band02,band03,band04,band05,band06,band07,band08,band09,band10].flatten
theorem extent : allRows.all (within 197 418) := by decide +kernel
end Sharp.Eighteen.Windows
