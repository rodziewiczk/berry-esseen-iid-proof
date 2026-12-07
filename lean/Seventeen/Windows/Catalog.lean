module
public import Seventeen.Windows.Band00
public import Seventeen.Windows.Band01
public import Seventeen.Windows.Band02
public import Seventeen.Windows.Band03
public import Seventeen.Windows.Band04
public import Seventeen.Windows.Band05
public import Seventeen.Windows.Band06
public import Seventeen.Windows.Band07
public import Seventeen.Windows.Band08
public import Seventeen.Windows.Band09
public import Seventeen.Windows.Band10
@[expose] public section
open Sharp.FixedIndex
open Sharp.Fifteen (WindowRow)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Sharp.Seventeen.Windows
def allRows : List Window := [band00,band01,band02,band03,band04,band05,band06,band07,band08,band09,band10].flatten
theorem extent : allRows.all (within 197 421) := by decide +kernel
end Sharp.Seventeen.Windows
