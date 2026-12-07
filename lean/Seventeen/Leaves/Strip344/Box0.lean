module

public import Seventeen.CountPlacement.Strip344

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip344

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(71/64),
   [],
   [⟨6, (43/105), (23/56), 0, (16371431/1250000000), (4056834747/2000000000), (-3125000000000000000000/6454055277790370056933), 3⟩],
   [⟨6, (43/105), (23/56), (1/2), (5306990529/10000000000), (4056834747/2000000000), (-16875000000000000000000/70994608055694070626263), 2⟩],
   (-2316171924441715884038839772542221457/3184179566174325619000000000000000000)⟩

theorem checked0 : input0.check 17 strip344Cell0 strip344Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (43/105), (23/56), (-1/2), (-5130583743/10000000000), (4056834747/2000000000), (-16875000000000000000000/70994608055694070626263), 2⟩],
   [⟨7, (43/105), (689/1680), 0, 0, (20279704251/10000000000), (1468750000000000000000/106468447316281105707897), 2⟩, ⟨7, (689/1680), (23/56), 0, 0, (4056834747/2000000000), (125000000000000000000/14198921614028431807513), 2⟩],
   (104724375000/1638743309059)⟩

theorem checked1 : input1.check 17 strip344Cell1 strip344Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (43/105), (689/1680), 0, 0, (20279704251/10000000000), (1468750000000000000000/106468447316281105707897), 2⟩, ⟨7, (689/1680), (23/56), 0, 0, (4056834747/2000000000), (125000000000000000000/14198921614028431807513), 2⟩],
   [⟨7, (43/105), (23/56), (1/2), (2463269671/5000000000), (4056834747/2000000000), (3625000000000000000000/14198921614028431807513), 3⟩],
   (302855558341774715991/419518287119104000000)⟩

theorem checked2 : input2.check 17 strip344Cell2 strip344Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip344Box0.domain 17)
  | 0 => some ⟨strip344Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip344Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip344Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip344Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip344
