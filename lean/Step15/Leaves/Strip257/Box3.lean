module

public import Step15.CountPlacement.Strip257

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip257

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input20 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (257/840), (43/140), (-13/16), (-3951945503/5000000000), (17866426159/10000000000), (-29375000000000000000000/125064983085782489968253), 2⟩],
   [⟨5, (257/840), (43/140), (-3/4), (-1812783199/2500000000), (17866426159/10000000000), (-25000000000000000000000/125064983085782489968253), 2⟩],
   (-2373925812590915476364294929566236643/3865030373076895861996093750000000000)⟩

theorem checked20 : input20.check 15 strip257Cell20 strip257Box3.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (257/840), (43/140), (-3/4), (-1812783199/2500000000), (17866426159/10000000000), (-25000000000000000000000/125064983085782489968253), 2⟩],
   [⟨5, (257/840), (43/140), (-1/2), (-4602138691/10000000000), (17866426159/10000000000), (-7500000000000000000000/125064983085782489968253), 2⟩],
   (-160170825773437500000/989447775507685340671)⟩

theorem checked21 : input21.check 15 strip257Cell21 strip257Box3.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(3/4),
   [(7/4)],
   [⟨5, (257/840), (43/140), (-1/2), (-4602138691/10000000000), (17866426159/10000000000), (-7500000000000000000000/125064983085782489968253), 2⟩],
   [⟨5, (257/840), (43/140), 0, (709150393/10000000000), (17866426159/10000000000), (429687500000000000000/1954140361139463516117), 3⟩],
   (22187583404699672547/57536307255303250000)⟩

theorem checked22 : input22.check 15 strip257Cell22 strip257Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip257Box3.domain 15)
  | 20 => some ⟨strip257Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip257Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip257Cell22, input22.certify checked22⟩
  | _ => none

theorem covers3 : strip257Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip257
