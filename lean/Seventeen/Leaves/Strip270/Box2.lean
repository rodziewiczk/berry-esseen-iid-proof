module

public import Seventeen.CountPlacement.Strip270

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip270

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨6, (9/28), (271/840), (-1/2), (-4635830087/10000000000), (4818656427/2500000000), (812500000000000000000/101191784979321788784333), 2⟩],
   [⟨6, (9/28), (271/840), 0, (347412339/5000000000), (4818656427/2500000000), (27062500000000000000000/101191784979321788784333), 3⟩],
   (69816250000/66551046369)⟩

theorem checked12 : input12.check 17 strip270Cell12 strip270Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨6, (9/28), (271/840), 0, (347412339/5000000000), (4818656427/2500000000), (27062500000000000000000/101191784979321788784333), 3⟩],
   [⟨6, (9/28), (271/840), (1/2), (353609163/625000000), (4818656427/2500000000), (53312500000000000000000/101191784979321788784333), 4⟩],
   (6392978513942027343/5545920530750000000)⟩

theorem checked13 : input13.check 17 strip270Cell13 strip270Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip270Box2.domain 17)
  | 12 => some ⟨strip270Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip270Cell13, input13.certify checked13⟩
  | _ => none

theorem covers2 : strip270Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip270
