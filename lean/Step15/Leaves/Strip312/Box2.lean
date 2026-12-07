module

public import Step15.CountPlacement.Strip312

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip312

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(49/64),
   [(3/2)],
   [⟨6, (13/35), (313/840), (-1/2), (-304566547/625000000), (18725948293/10000000000), (-3125000000000000000000/65540819015796099545521), 2⟩],
   [⟨6, (13/35), (313/840), 0, (76555513/2000000000), (18725948293/10000000000), (898437500000000000000/4096301189335528988997), 3⟩],
   (523621875000/690956982001)⟩

theorem checked5 : input5.check 15 strip312Cell5 strip312Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (13/35), (313/840), 0, (76555513/2000000000), (18725948293/10000000000), (898437500000000000000/4096301189335528988997), 3⟩],
   [⟨6, (13/35), (313/840), (1/2), (5331562129/10000000000), (18725948293/10000000000), (664062500000000000000/1365433729778509662999), 4⟩],
   (294166172462031513/340163437292800000)⟩

theorem checked6 : input6.check 15 strip312Cell6 strip312Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip312Box2.domain 15)
  | 5 => some ⟨strip312Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip312Cell6, input6.certify checked6⟩
  | _ => none

theorem covers2 : strip312Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip312
