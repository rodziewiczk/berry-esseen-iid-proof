module

public import Step15.CountPlacement.Strip311

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip311

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(49/64),
   [(3/2)],
   [⟨6, (311/840), (13/35), (-1/2), (-606909197/1250000000), (18713740451/10000000000), (-5000000000000000000000/130996183144386433247143), 2⟩],
   [⟨6, (311/840), (13/35), 0, (411077319/10000000000), (18713740451/10000000000), (2441406250000000000/10660496677370698221), 3⟩],
   (1555312500000/1966361853053)⟩

theorem checked5 : input5.check 15 strip311Cell5 strip311Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (311/840), (13/35), 0, (411077319/10000000000), (18713740451/10000000000), (2441406250000000000/10660496677370698221), 3⟩],
   [⟨6, (311/840), (13/35), (1/2), (1339114693/2500000000), (18713740451/10000000000), (15869140625000000000/31981490032112094663), 3⟩],
   (2140978203221199363/2457952316316250000)⟩

theorem checked6 : input6.check 15 strip311Cell6 strip311Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip311Box2.domain 15)
  | 5 => some ⟨strip311Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip311Cell6, input6.certify checked6⟩
  | _ => none

theorem covers2 : strip311Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip311
