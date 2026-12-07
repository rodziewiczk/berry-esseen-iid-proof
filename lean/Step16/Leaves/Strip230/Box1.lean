module

public import Step16.CountPlacement.Strip230

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip230

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (23/84), (11/40), 0, (64017349/2500000000), (178605711/100000000), (-500000000/2232571387), 2⟩],
   [⟨4, (23/84), (11/40), (1/4), (2762113147/10000000000), (178605711/100000000), (-187500000/2232571387), 2⟩],
   (-823285239428495957518265676931686329/3074684525536230512500000000000000000)⟩

theorem checked5 : input5.check 16 strip230Cell5 strip230Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(59/64),
   [0],
   [⟨4, (23/84), (11/40), (1/4), (2762113147/10000000000), (178605711/100000000), (-187500000/2232571387), 2⟩],
   [⟨4, (23/84), (11/40), (1/2), (5297741857/10000000000), (178605711/100000000), (40000000000000000000/714422844000178605711), 2⟩],
   (418897500/1564037743)⟩

theorem checked6 : input6.check 16 strip230Cell6 strip230Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨5, (23/84), (11/40), (-1/2), (-4145611353/10000000000), (178605711/100000000), (40000000000000000000/714422844000178605711), 2⟩],
   [⟨5, (23/84), (11/40), 0, (166855377/1250000000), (178605711/100000000), (80000000000000000000/238140948000059535237), 3⟩],
   (274039218894351919239/782018871500000000000)⟩

theorem checked7 : input7.check 16 strip230Cell7 strip230Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip230Box1.domain 16)
  | 5 => some ⟨strip230Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip230Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip230Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip230Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip230
