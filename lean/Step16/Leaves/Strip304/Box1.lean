module

public import Step16.CountPlacement.Strip304

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip304

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (38/105), (61/168), (-1/2), (-4997482629/10000000000), (9617839387/5000000000), (-16250000000/100987313553), 2⟩],
   [⟨6, (38/105), (61/168), 0, (67856443/5000000000), (9617839387/5000000000), (20000000000000000000000/201974627148050493656787), 2⟩],
   (383989375000/1019570013027)⟩

theorem checked9 : input9.check 16 strip304Cell9 strip304Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (38/105), (61/168), 0, (67856443/5000000000), (9617839387/5000000000), (20000000000000000000000/201974627148050493656787), 2⟩],
   [⟨6, (38/105), (61/168), (1/2), (5134176923/10000000000), (9617839387/5000000000), (72500000000000000000000/201974627148050493656787), 3⟩],
   (38579254059524580703/43501653889152000000)⟩

theorem checked10 : input10.check 16 strip304Cell10 strip304Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip304Box1.domain 16)
  | 9 => some ⟨strip304Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip304Cell10, input10.certify checked10⟩
  | _ => none

theorem covers1 : strip304Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip304
