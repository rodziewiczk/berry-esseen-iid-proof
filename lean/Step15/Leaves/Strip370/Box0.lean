module

public import Step15.CountPlacement.Strip370

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip370

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨6, (37/84), (247/560), 0, 0, (9614977057/5000000000), (-43125000000000000000000/134609678767522271430649), 2⟩, ⟨6, (247/560), (53/120), 0, 0, (4808169047/2500000000), (-3125000000000000000000/9616338092821068432533), 2⟩],
   [⟨6, (37/84), (53/120), (1/2), (5085632507/10000000000), (4808169047/2500000000), (-625000000000000000000/9616338092821068432533), 2⟩],
   (-11828885653683827919030478725432013239/71113963014689238765625000000000000000)⟩

theorem checked0 : input0.check 15 strip370Cell0 strip370Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [(3/2)],
   [⟨7, (37/84), (53/120), (-1/2), (-1243864043/2500000000), (4808169047/2500000000), (-625000000000000000000/9616338092821068432533), 2⟩],
   [⟨7, (37/84), (53/120), 0, (53492017/2500000000), (4808169047/2500000000), (39062500000000000000/200340376974167563197), 3⟩],
   (24844000367982461589/71943049214425000000)⟩

theorem checked1 : input1.check 15 strip370Cell1 strip370Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip370Box0.domain 15)
  | 0 => some ⟨strip370Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip370Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip370Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip370
