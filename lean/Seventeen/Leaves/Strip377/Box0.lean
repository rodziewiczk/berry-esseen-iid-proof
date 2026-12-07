module

public import Seventeen.CountPlacement.Strip377

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip377

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨7, (377/840), (151/336), 0, 0, (2563713759/1250000000), (-134375000000000000000000/430703911457685900017907), 2⟩, ⟨7, (151/336), (9/20), 0, 0, (20512191497/10000000000), (-1300000000000000000000/4102438298912940373629), 2⟩],
   [⟨7, (377/840), (9/20), (1/2), (5060064053/10000000000), (20512191497/10000000000), (-100000000000000000000/1367479432970980124543), 2⟩],
   (-2631336439395936647410303832148197186531/12936437951391401720000000000000000000000)⟩

theorem checked0 : input0.check 17 strip377Cell0 strip377Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [(3/2)],
   [⟨8, (377/840), (9/20), (-1/2), (-5028520623/10000000000), (20512191497/10000000000), (-100000000000000000000/1367479432970980124543), 2⟩],
   [⟨8, (377/840), (9/20), 0, (1269103/100000000), (20512191497/10000000000), (125000000000000000000/732578267810456515391), 2⟩],
   (243051946491949702947/434084451441160000000)⟩

theorem checked1 : input1.check 17 strip377Cell1 strip377Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip377Box0.domain 17)
  | 0 => some ⟨strip377Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip377Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip377Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip377
