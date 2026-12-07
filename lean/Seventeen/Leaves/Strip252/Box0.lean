module

public import Seventeen.CountPlacement.Strip252

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip252

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(9/8),
   [0],
   [⟨4, (3/10), (253/840), (1/4), (1591979191/5000000000), (3783158017/2000000000), (-182750000000000000000000/397231591757095314620247), 3⟩],
   [⟨4, (3/10), (253/840), (1/2), (5794418401/10000000000), (3783158017/2000000000), (-130250000000000000000000/397231591757095314620247), 2⟩],
   (-474462324254100396565021464870363/442359550337084101562500000000000)⟩

theorem checked0 : input0.check 17 strip252Cell0 strip252Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (3/10), (253/840), (-1/2), (-4802874729/10000000000), (3783158017/2000000000), (-130250000000000000000000/397231591757095314620247), 2⟩],
   [⟨5, (3/10), (253/840), 0, (156778147/10000000000), (3783158017/2000000000), (-25250000000000000000000/397231591757095314620247), 2⟩],
   (-5499373180609242480858899/8624666458540115244800000)⟩

theorem checked1 : input1.check 17 strip252Cell1 strip252Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip252Box0.domain 17)
  | 0 => some ⟨strip252Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip252Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip252Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip252
