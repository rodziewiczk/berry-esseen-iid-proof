module

public import UniformTail.Windows.Band00
public import UniformTail.Windows.Band01
public import UniformTail.Windows.Band02
public import UniformTail.Windows.Band03
public import UniformTail.Windows.Band04
public import UniformTail.Windows.Band05
public import UniformTail.Windows.Band06
public import UniformTail.Windows.Band07
public import UniformTail.Windows.Band08
public import UniformTail.Windows.Band09
public import UniformTail.Windows.Band10
public import UniformTail.Windows.Band11
public import UniformTail.Windows.Band12
public import UniformTail.Windows.Band13
public import UniformTail.Windows.Band14
public import UniformTail.Windows.Band15
public import UniformTail.Windows.Band16
public import UniformTail.Windows.Band17
public import UniformTail.Windows.Band18
public import UniformTail.Windows.Band19
public import UniformTail.Windows.Band20
public import UniformTail.Windows.Band21
public import UniformTail.Windows.Band22
public import UniformTail.Windows.Band23

@[expose] public section
namespace Sharp.UniformTail.Windows
open Sharp.FixedIndex Sharp.Fifteen
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def allWindows : List CertifiedWindow := [band00,band01,band02,band03,band04,band05,band06,band07,band08,band09,band10,band11,band12,band13,band14,band15,band16,band17,band18,band19,band20,band21,band22,band23].flatten

end Sharp.UniformTail.Windows
