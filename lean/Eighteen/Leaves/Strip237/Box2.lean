module

public import Eighteen.CountPlacement.Strip237

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip237

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input13 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (79/280), (17/60), 0, (249849109/10000000000), (3823610859/2000000000), (-1000000000000000000000/19118054292047109821709), 2⟩],
   [⟨5, (79/280), (17/60), (1/4), (2781133053/10000000000), (3823610859/2000000000), (1562500000000000000/19914639891973184039), 2⟩],
   (113120000000/301528484983)⟩

theorem checked13 : input13.check 18 strip237Cell13 strip237Box2.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(55/64),
   [0],
   [⟨5, (79/280), (17/60), (1/4), (2781133053/10000000000), (3823610859/2000000000), (1562500000000000000/19914639891973184039), 2⟩],
   [⟨5, (79/280), (17/60), (1/2), (5286615611/10000000000), (3823610859/2000000000), (12500000000000000000/59743919675919552117), 3⟩],
   (834260000000/904585454949)⟩

theorem checked14 : input14.check 18 strip237Cell14 strip237Box2.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨6, (79/280), (17/60), (-1/2), (-118498709/312500000), (3823610859/2000000000), (12500000000000000000/59743919675919552117), 3⟩],
   [⟨6, (79/280), (17/60), 0, (71993193/400000000), (3823610859/2000000000), (9375000000000000000/19914639891973184039), 3⟩],
   (1034750461407739657/753821212457500000)⟩

theorem checked15 : input15.check 18 strip237Cell15 strip237Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip237Box2.domain 18)
  | 13 => some ⟨strip237Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip237Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip237Cell15, input15.certify checked15⟩
  | _ => none

theorem covers2 : strip237Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip237
