module

public import Eighteen.CountPlacement.Strip320

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip320

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨6, (8/21), (107/280), 0, (5435341/1250000000), (20615466257/10000000000), (-4100000000000000000000/9620550918185654949789), 3⟩],
   [⟨6, (8/21), (107/280), (1/2), (5171513213/10000000000), (20615466257/10000000000), (-5300000000000000000000/28861652754556964849367), 2⟩],
   (-4981229593216376828893422850443734451/8676294099369628326400000000000000000)⟩

theorem checked0 : input0.check 18 strip320Cell0 strip320Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (8/21), (107/280), (-1/2), (-5097836433/10000000000), (20615466257/10000000000), (-5300000000000000000000/28861652754556964849367), 2⟩],
   [⟨7, (8/21), (641/1680), 0, 0, (10304662297/5000000000), (14453125000000000000/225414487745488530027), 2⟩, ⟨7, (641/1680), (107/280), 0, 0, (20615466257/10000000000), (26562500000000000000/450963324382866633877), 2⟩],
   (1570865625/6313071778)⟩

theorem checked1 : input1.check 18 strip320Cell1 strip320Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (8/21), (641/1680), 0, 0, (10304662297/5000000000), (14453125000000000000/225414487745488530027), 2⟩, ⟨7, (641/1680), (107/280), 0, 0, (20615466257/10000000000), (26562500000000000000/450963324382866633877), 2⟩],
   [⟨7, (8/21), (107/280), (1/2), (4989570873/10000000000), (20615466257/10000000000), (135937500000000000000/450963324382866633877), 3⟩],
   (839192276377084899717/1010091484480000000000)⟩

theorem checked2 : input2.check 18 strip320Cell2 strip320Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip320Box0.domain 18)
  | 0 => some ⟨strip320Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip320Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip320Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip320Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip320
