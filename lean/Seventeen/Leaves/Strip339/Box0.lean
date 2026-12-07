module

public import Seventeen.CountPlacement.Strip339

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip339

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨6, (113/280), (17/42), 0, (8098963/2000000000), (20238095239/10000000000), (-92500000000000000000000/212499999994932646511823), 3⟩],
   [⟨6, (113/280), (17/42), (1/2), (5197082987/10000000000), (20238095239/10000000000), (-40000000000000000000000/212499999994932646511823), 2⟩],
   (-2789903602195762287997150099904879937/4901580435960132679700000000000000000)⟩

theorem checked0 : input0.check 17 strip339Cell0 strip339Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (113/280), (17/42), (-1/2), (-2556158483/5000000000), (20238095239/10000000000), (-40000000000000000000000/212499999994932646511823), 2⟩],
   [⟨7, (113/280), (97/240), 0, 0, (20233317889/10000000000), (62500000000000000000/979031510804543577717), 2⟩, ⟨7, (97/240), (17/42), 0, 0, (20238095239/10000000000), (12500000000000000000000/212500000038276794401131), 2⟩],
   (21782670000000/92583658997717)⟩

theorem checked1 : input1.check 17 strip339Cell1 strip339Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (113/280), (97/240), 0, 0, (20233317889/10000000000), (62500000000000000000/979031510804543577717), 2⟩, ⟨7, (97/240), (17/42), 0, 0, (20238095239/10000000000), (12500000000000000000000/212500000038276794401131), 2⟩],
   [⟨7, (113/280), (17/42), (1/2), (4970110969/10000000000), (20238095239/10000000000), (65000000000000000000000/212500000038276794401131), 3⟩],
   (6927820664767562931/9258365899771700000)⟩

theorem checked2 : input2.check 17 strip339Cell2 strip339Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip339Box0.domain 17)
  | 0 => some ⟨strip339Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip339Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip339Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip339Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip339
