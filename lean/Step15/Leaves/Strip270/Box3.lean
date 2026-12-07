module

public import Step15.CountPlacement.Strip270

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip270

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input16 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (9/28), (271/840), 0, (9534161/312500000), (18105358229/10000000000), (19531250000000000000/220030395181670102239), 2⟩],
   [⟨5, (9/28), (271/840), (1/4), (570342319/2000000000), (18105358229/10000000000), (449218750000000000000/1980273556635030920151), 3⟩],
   (55853000000/66551046369)⟩

theorem checked16 : input16.check 15 strip270Cell16 strip270Box3.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(51/64),
   [0],
   [⟨5, (9/28), (271/840), (1/4), (570342319/2000000000), (18105358229/10000000000), (449218750000000000000/1980273556635030920151), 3⟩],
   [⟨5, (9/28), (271/840), (1/2), (5319921011/10000000000), (18105358229/10000000000), (722656250000000000000/1980273556635030920151), 3⟩],
   (32086811338166264113/24956642388375000000)⟩

theorem checked17 : input17.check 15 strip270Cell17 strip270Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip270Box3.domain 15)
  | 16 => some ⟨strip270Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip270Cell17, input17.certify checked17⟩
  | _ => none

theorem covers3 : strip270Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip270
