module

public import Eighteen.CountPlacement.Strip237

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip237

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (79/280), (17/60), (-1/2), (-4721344491/10000000000), (3823610859/2000000000), (-2000000000000000000000/6372684764015703273903), 2⟩],
   [⟨5, (79/280), (17/60), 0, (249849109/10000000000), (3823610859/2000000000), (-1000000000000000000000/19118054292047109821709), 2⟩],
   (-28544038142045025978539452390852621/181582491933787784000000000000000000)⟩

theorem checked11 : input11.check 18 strip237Cell11 strip237Box1.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (79/280), (17/60), 0, (249849109/10000000000), (3823610859/2000000000), (-1000000000000000000000/19118054292047109821709), 2⟩],
   [⟨5, (79/280), (17/60), (1/4), (2781133053/10000000000), (3823610859/2000000000), (1562500000000000000/19914639891973184039), 2⟩],
   (49030687859818609/150764242491500000)⟩

theorem checked12 : input12.check 18 strip237Cell12 strip237Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip237Box1.domain 18)
  | 11 => some ⟨strip237Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip237Cell12, input12.certify checked12⟩
  | _ => none

theorem covers1 : strip237Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip237
