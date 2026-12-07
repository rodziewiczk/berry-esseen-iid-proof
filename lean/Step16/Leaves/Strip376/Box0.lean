module

public import Step16.CountPlacement.Strip376

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip376

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨7, (47/105), (377/840), (-1/2), (-1019412073/2000000000), (4973726321/2500000000), (-446875000/1305603159), 3⟩],
   [⟨7, (47/105), (43/96), 0, 0, (1243199819/625000000), (-50000000/596735913), 2⟩, ⟨7, (43/96), (251/560), 0, 0, (3978488073/2000000000), (-3000000000/34811770637), 2⟩, ⟨7, (251/560), (1507/3360), 0, 0, (795747057/400000000), (-4625000000/52220900613), 2⟩, ⟨7, (1507/3360), (377/840), 0, 0, (4973726321/2500000000), (-118750000/1305603159), 2⟩],
   (-1973998685638786383363313257845895123/7806659728549917082578125000000000000)⟩

theorem checked0 : input0.check 16 strip376Cell0 strip376Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨7, (47/105), (43/96), 0, 0, (1243199819/625000000), (-50000000/596735913), 2⟩, ⟨7, (43/96), (251/560), 0, 0, (3978488073/2000000000), (-3000000000/34811770637), 2⟩, ⟨7, (251/560), (1507/3360), 0, 0, (795747057/400000000), (-4625000000/52220900613), 2⟩, ⟨7, (1507/3360), (377/840), 0, 0, (4973726321/2500000000), (-118750000/1305603159), 2⟩],
   [⟨7, (47/105), (377/840), (1/2), (4928408071/10000000000), (4973726321/2500000000), (67000000000000000000000/417793010964104448252741), 2⟩],
   (177034062500/322738062677)⟩

theorem checked1 : input1.check 16 strip376Cell1 strip376Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨8, (47/105), (377/840), (-1/2), (-459389753/1000000000), (4973726321/2500000000), (67000000000000000000000/417793010964104448252741), 2⟩],
   [⟨8, (47/105), (377/840), 0, (74346103/1000000000), (4973726321/2500000000), (172000000000000000000000/417793010964104448252741), 3⟩],
   (14853825726296004189/25819045014160000000)⟩

theorem checked2 : input2.check 16 strip376Cell2 strip376Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip376Box0.domain 16)
  | 0 => some ⟨strip376Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip376Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip376Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip376Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip376
