module

public import Step16.CountPlacement.Strip382

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip382

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨7, (191/420), (383/840), (-1/2), (-158107369/312500000), (1992224113/1000000000), (-20875000000/52295882961), 3⟩],
   [⟨7, (191/420), (1529/3360), 0, 0, (19919050323/10000000000), (-737500000/5228750709), 2⟩, ⟨7, (1529/3360), (51/112), 0, 0, (19920121097/10000000000), (-2500000000/17430105959), 2⟩, ⟨7, (51/112), (1531/3360), 0, 0, (19921184699/10000000000), (-7625000000/52293109827), 2⟩, ⟨7, (1531/3360), (383/840), 0, 0, (1992224113/1000000000), (-7750000000/52295882961), 2⟩],
   (-416187388610352986420152800503565278517/963662740068658318792000000000000000000)⟩

theorem checked0 : input0.check 16 strip382Cell0 strip382Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨7, (191/420), (1529/3360), 0, 0, (19919050323/10000000000), (-737500000/5228750709), 2⟩, ⟨7, (1529/3360), (51/112), 0, 0, (19920121097/10000000000), (-2500000000/17430105959), 2⟩, ⟨7, (51/112), (1531/3360), 0, 0, (19921184699/10000000000), (-7625000000/52293109827), 2⟩, ⟨7, (1531/3360), (383/840), 0, 0, (1992224113/1000000000), (-7750000000/52295882961), 2⟩],
   [⟨7, (191/420), (383/840), (1/2), (1237863417/2500000000), (1992224113/1000000000), (43000000000000000000000/418367063772104591765943), 2⟩],
   (39376365000000/108899024219233)⟩

theorem checked1 : input1.check 16 strip382Cell1 strip382Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨8, (191/420), (383/840), (-1/2), (-590382263/1250000000), (1992224113/1000000000), (43000000000000000000000/418367063772104591765943), 2⟩],
   [⟨8, (191/420), (383/840), 0, (566839153/10000000000), (1992224113/1000000000), (148000000000000000000000/418367063772104591765943), 3⟩],
   (3716542446801403023/6806189013702062500)⟩

theorem checked2 : input2.check 16 strip382Cell2 strip382Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip382Box0.domain 16)
  | 0 => some ⟨strip382Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip382Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip382Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip382Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip382
