module

public import Step16.CountPlacement.Strip288

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip288

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (12/35), (289/840), (-1/2), (-478816069/1000000000), (19002267439/10000000000), (-52750000000/99761904039), 3⟩],
   [⟨5, (12/35), (577/1680), 0, 0, (18994434679/10000000000), (-26000000000/99720782049), 2⟩, ⟨5, (577/1680), (289/840), 0, 0, (19002267439/10000000000), (-26500000000/99761904039), 2⟩],
   (-2328488310305314570168256038695037148121/2929017168526776613120000000000000000000)⟩

theorem checked0 : input0.check 16 strip288Cell0 strip288Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (12/35), (577/1680), 0, 0, (18994434679/10000000000), (-26000000000/99720782049), 2⟩, ⟨5, (577/1680), (289/840), 0, 0, (19002267439/10000000000), (-26500000000/99761904039), 2⟩],
   [⟨5, (12/35), (289/840), (1/4), (2480478909/10000000000), (19002267439/10000000000), (-13375000000/99761904039), 2⟩],
   (-1126875869931345420427359/1830635730329235383200000)⟩

theorem checked1 : input1.check 16 strip288Cell1 strip288Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip288Box0.domain 16)
  | 0 => some ⟨strip288Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip288Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip288Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip288
