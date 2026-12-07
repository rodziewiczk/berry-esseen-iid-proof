module

public import Step16.CountPlacement.Strip298

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip298

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨5, (149/420), (299/840), (-1/2), (-1161373861/2500000000), (598501101/312500000), (-62750000000/100548184947), 3⟩],
   [⟨5, (149/420), (299/840), 0, (313229/200000000), (598501101/312500000), (-36500000000/100548184947), 3⟩],
   (-21831265589845244142774896674440687260127/20680267558183814779760000000000000000000)⟩

theorem checked0 : input0.check 16 strip298Cell0 strip298Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨5, (149/420), (299/840), 0, (313229/200000000), (598501101/312500000), (-36500000000/100548184947), 3⟩],
   [⟨5, (149/420), (299/840), (1/8), (630013017/5000000000), (598501101/312500000), (-29937500000/100548184947), 2⟩],
   (-228578958486703125000/258503344477297684747)⟩

theorem checked1 : input1.check 16 strip298Cell1 strip298Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨5, (149/420), (199/560), (1/8), (27193693/200000000), (19144855973/10000000000), (-9812500000/33503497951), 2⟩],
   [⟨5, (149/420), (199/560), (3/16), (498105843/2500000000), (19144855973/10000000000), (-8718750000/33503497951), 2⟩],
   (-1476728263732914062500/1836255797901806088639)⟩

theorem checked2 : input2.check 16 strip298Cell2 strip298Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨5, (199/560), (299/840), (1/8), (68193563/500000000), (598501101/312500000), (-29937500000/100548184947), 2⟩],
   [⟨5, (199/560), (299/840), (3/16), (998316649/5000000000), (598501101/312500000), (-26656250000/100548184947), 2⟩],
   (-376095018454681640625/459907916587943940527)⟩

theorem checked3 : input3.check 16 strip298Cell3 strip298Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(65/64),
   [(-1/8), (12639/8192)],
   [⟨5, (149/420), (299/840), (3/16), (23645863/125000000), (598501101/312500000), (-26656250000/100548184947), 2⟩],
   [⟨5, (149/420), (299/840), (1/4), (1264399951/5000000000), (598501101/312500000), (-23375000000/100548184947), 2⟩],
   (-2921092607065130859375/4136053511636762955952)⟩

theorem checked4 : input4.check 16 strip298Cell4 strip298Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(65/64),
   [0],
   [⟨5, (149/420), (299/840), (1/4), (1264399951/5000000000), (598501101/312500000), (-23375000000/100548184947), 2⟩],
   [⟨5, (149/420), (299/840), (1/2), (1279814903/2500000000), (598501101/312500000), (-10250000000/100548184947), 2⟩],
   (-3990498588715824992982449547/6617685618618820729523200000)⟩

theorem checked5 : input5.check 16 strip298Cell5 strip298Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip298Box0.domain 16)
  | 0 => some ⟨strip298Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip298Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip298Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip298Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip298Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip298Cell5, input5.certify checked5⟩
  | _ => none

theorem covers0 : strip298Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip298
