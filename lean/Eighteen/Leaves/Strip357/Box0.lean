module

public import Eighteen.CountPlacement.Strip357

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip357

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨7, (17/40), (1429/3360), 0, 0, (5243777251/2500000000), (-11468750000000000000000/36706440754880499294783), 2⟩, ⟨7, (1429/3360), (143/336), 0, 0, (20977013051/10000000000), (-2890625000000000000000/9177443208945177031971), 2⟩, ⟨7, (143/336), (477/1120), 0, 0, (10489454663/5000000000), (-11656250000000000000000/36713091314774874057471), 2⟩, ⟨7, (477/1120), (179/420), 0, 0, (2098079783/1000000000), (-47000000000000000000000/146865584797150473144009), 2⟩],
   [⟨7, (17/40), (179/420), (1/2), (2505589853/5000000000), (2098079783/1000000000), (-4000000000000000000000/48955194932383491048003), 2⟩],
   (-2040431673074246090034686763647013/8630747884156629101562500000000000)⟩

theorem checked0 : input0.check 18 strip357Cell0 strip357Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨8, (17/40), (179/420), (-1/2), (-5069213551/10000000000), (2098079783/1000000000), (-4000000000000000000000/48955194932383491048003), 2⟩],
   [⟨8, (17/40), (179/420), 0, (40762589/5000000000), (2098079783/1000000000), (143750000000000000000/917909905168022340651), 2⟩],
   (1117060000000/1932881123353)⟩

theorem checked1 : input1.check 18 strip357Cell1 strip357Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨8, (17/40), (179/420), 0, (40762589/5000000000), (2098079783/1000000000), (143750000000000000000/917909905168022340651), 2⟩],
   [⟨8, (17/40), (179/420), (1/2), (5036386369/10000000000), (2098079783/1000000000), (362500000000000000000/917909905168022340651), 3⟩],
   (7772765554826967/12080507020956250)⟩

theorem checked2 : input2.check 18 strip357Cell2 strip357Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip357Box0.domain 18)
  | 0 => some ⟨strip357Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip357Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip357Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip357Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip357
