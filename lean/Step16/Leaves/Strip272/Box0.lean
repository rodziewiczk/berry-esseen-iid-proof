module

public import Step16.CountPlacement.Strip272

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip272

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(37/32),
   [0],
   [⟨4, (34/105), (13/40), (1/4), (811733551/2500000000), (4683748499/2500000000), (-1187500000/2341874249), 3⟩],
   [⟨4, (34/105), (13/40), (1/2), (735993983/1250000000), (4683748499/2500000000), (-875000000/2341874249), 3⟩],
   (-42181393660192716045711633753643778993/36959742920011877000000000000000000000)⟩

theorem checked0 : input0.check 16 strip272Cell0 strip272Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (34/105), (13/40), (-1/2), (-976390597/2000000000), (4683748499/2500000000), (-875000000/2341874249), 3⟩],
   [⟨5, (34/105), (13/40), 0, (2007611/625000000), (4683748499/2500000000), (-250000000/2341874249), 2⟩],
   (-25744005306887835539451/42239706194299288000000)⟩

theorem checked1 : input1.check 16 strip272Cell1 strip272Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip272Box0.domain 16)
  | 0 => some ⟨strip272Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip272Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip272Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip272
