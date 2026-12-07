module

public import Step15.CountPlacement.Strip243

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip243

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input34 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (81/280), (34772181886411/120000000000000), (-25/32), (-7211647393/10000000000), (17569970811/10000000000), (-7428647430312500000/102150993080663139511), 2⟩],
   [⟨5, (81/280), (34772181886411/120000000000000), (-3/4), (-6857684339/10000000000), (17569970811/10000000000), (-241306839503437500000/4392492702468514998973), 2⟩],
   (-1783555743201245373385340631628875000000/10322038802967558939158994974299127570099)⟩

theorem checked34 : input34.check 15 strip243Cell34 strip243Box8.domain := by decide +kernel

def input35 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (81/280), (61/210), (-3/4), (-436813489/625000000), (17582652243/10000000000), (-7500000000000000000000/123078565675149205158863), 2⟩],
   [⟨5, (81/280), (61/210), (-1/2), (-2078039479/5000000000), (17582652243/10000000000), (39062500000000000000/480775647274577606763), 2⟩],
   (2792650000000/8120945615463)⟩

theorem checked35 : input35.check 15 strip243Cell35 strip243Box8.domain := by decide +kernel

def input36 : CountLeafInput :=
  ⟨(11/16),
   [(7/4)],
   [⟨5, (81/280), (61/210), (-1/2), (-2078039479/5000000000), (17582652243/10000000000), (39062500000000000000/480775647274577606763), 2⟩],
   [⟨5, (81/280), (61/210), 0, (1352294157/10000000000), (17582652243/10000000000), (19531250000000000000/53419516363841956307), 3⟩],
   (141145152312798361/365442552695835000)⟩

theorem checked36 : input36.check 15 strip243Cell36 strip243Box8.domain := by decide +kernel

def lookup8 : ℕ → Option (CertifiedRectangle strip243Box8.domain 15)
  | 34 => some ⟨strip243Cell34, input34.certify checked34⟩
  | 35 => some ⟨strip243Cell35, input35.certify checked35⟩
  | 36 => some ⟨strip243Cell36, input36.certify checked36⟩
  | _ => none

theorem covers8 : strip243Box8.checkLeaves lookup8 := by decide +kernel

end Sharp.Step15.Leaves.Strip243
