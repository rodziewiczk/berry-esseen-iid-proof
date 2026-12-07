module

public import Step15.CountPlacement.Strip322

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip322

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (23/60), (323/840), (-1/2), (-2505142501/5000000000), (4710346817/2500000000), (-18750000000000000000000/131889710851751456026577), 2⟩],
   [⟨6, (23/60), (323/840), 0, (14369101/1000000000), (4710346817/2500000000), (253906250000000000000/2060776732482756144171), 2⟩],
   (112204687500/258596776553)⟩

theorem checked3 : input3.check 15 strip322Cell3 strip322Box2.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (23/60), (323/840), 0, (14369101/1000000000), (4710346817/2500000000), (253906250000000000000/2060776732482756144171), 2⟩],
   [⟨6, (23/60), (323/840), (1/2), (1025389909/2000000000), (4710346817/2500000000), (800781250000000000000/2060776732482756144171), 3⟩],
   (8348316888009392847/10343871062120000000)⟩

theorem checked4 : input4.check 15 strip322Cell4 strip322Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip322Box2.domain 15)
  | 3 => some ⟨strip322Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip322Cell4, input4.certify checked4⟩
  | _ => none

theorem covers2 : strip322Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip322
