module
public import Step15.Windows.Band00
public import Step15.Windows.Band01
public import Step15.Windows.Band02
public import Step15.Windows.Band03
public import Step15.Windows.Band04
public import Step15.Windows.Band05
public import Step15.Windows.Band06
public import Step15.Windows.Band07
public import Step15.Windows.Band08
public import Step15.Windows.Band09
public import Step15.Windows.Band10
@[expose] public section
open Sharp.FixedIndex
open Sharp.Fifteen (WindowRow)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Sharp.Step15.Windows
def allRows : List Window := [band00,band01,band02,band03,band04,band05,band06,band07,band08,band09,band10].flatten
theorem extent : allRows.all (within 195 432) := by decide +kernel
end Sharp.Step15.Windows
