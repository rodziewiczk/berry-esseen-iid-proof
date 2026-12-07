module

public import Step15.CountPlacement.Strip322

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip322

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input1 : CountLeafInput :=
  ⟨(67/64),
   [(-1/4), (331/256)],
   [⟨5, (23/60), (323/840), 0, (262059/100000000), (4710346817/2500000000), (-53750000000000000000000/131889710851751456026577), 3⟩],
   [⟨5, (23/60), (323/840), (1/2), (5169524547/10000000000), (4710346817/2500000000), (-18750000000000000000000/131889710851751456026577), 2⟩],
   (-7335694112943626339643954034310594511/18077813205072276027880000000000000000)⟩

theorem checked1 : input1.check 15 strip322Cell1 strip322Box1.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (23/60), (323/840), (-1/2), (-2505142501/5000000000), (4710346817/2500000000), (-18750000000000000000000/131889710851751456026577), 2⟩],
   [⟨6, (23/60), (323/840), 0, (14369101/1000000000), (4710346817/2500000000), (253906250000000000000/2060776732482756144171), 2⟩],
   (7210493999001649539/20687742124240000000)⟩

theorem checked2 : input2.check 15 strip322Cell2 strip322Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip322Box1.domain 15)
  | 1 => some ⟨strip322Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip322Cell2, input2.certify checked2⟩
  | _ => none

theorem covers1 : strip322Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip322
