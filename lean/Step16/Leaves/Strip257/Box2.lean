module

public import Step16.CountPlacement.Strip257

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip257

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (257/840), (43/140), 0, (143273801/5000000000), (2306545699/1250000000), (3000000000000000000000/64583279572016145819893), 2⟩],
   [⟨5, (257/840), (43/140), (1/4), (2830876427/10000000000), (2306545699/1250000000), (11750000000000000000000/64583279572016145819893), 2⟩],
   (166441940000000/230145229021213)⟩

theorem checked8 : input8.check 16 strip257Cell8 strip257Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(53/64),
   [0],
   [⟨5, (257/840), (43/140), (1/4), (2830876427/10000000000), (2306545699/1250000000), (11750000000000000000000/64583279572016145819893), 2⟩],
   [⟨5, (257/840), (43/140), (1/2), (664168669/1250000000), (2306545699/1250000000), (20500000000000000000000/64583279572016145819893), 3⟩],
   (283733240000000/230145229021213)⟩

theorem checked9 : input9.check 16 strip257Cell9 strip257Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨6, (257/840), (43/140), (-1/2), (-3421997863/10000000000), (2306545699/1250000000), (20500000000000000000000/64583279572016145819893), 3⟩],
   [⟨6, (257/840), (43/140), 0, (91093961/400000000), (2306545699/1250000000), (38000000000000000000000/64583279572016145819893), 4⟩],
   (73781976181491913881/57536307255303250000)⟩

theorem checked10 : input10.check 16 strip257Cell10 strip257Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip257Box2.domain 16)
  | 8 => some ⟨strip257Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip257Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip257Cell10, input10.certify checked10⟩
  | _ => none

theorem covers2 : strip257Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip257
