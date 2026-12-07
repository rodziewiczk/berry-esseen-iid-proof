module

public import Eighteen.CountPlacement.Strip293

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip293

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨6, (293/840), (7/20), (-1/2), (-4983034287/10000000000), (4047221269/2000000000), (-8000000000000000000000/20236106344487230633833), 3⟩],
   [⟨6, (293/840), (587/1680), 0, 0, (4045629413/2000000000), (-1125000000000000000000/7866501635013288151241), 2⟩, ⟨6, (587/1680), (7/20), 0, 0, (4047221269/2000000000), (-1000000000000000000000/6745368781495743544611), 2⟩],
   (-163940568854869664188494829163568935163/357494824411482966272968750000000000000)⟩

theorem checked0 : input0.check 18 strip293Cell0 strip293Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨6, (293/840), (587/1680), 0, 0, (4045629413/2000000000), (-1125000000000000000000/7866501635013288151241), 2⟩, ⟨6, (587/1680), (7/20), 0, 0, (4047221269/2000000000), (-1000000000000000000000/6745368781495743544611), 2⟩],
   [⟨6, (293/840), (7/20), (1/4), (1211962269/5000000000), (4047221269/2000000000), (-500000000000000000000/20236106344487230633833), 2⟩],
   (-113822608644000000000/2287966876233490984147)⟩

theorem checked1 : input1.check 18 strip293Cell1 strip293Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(15/16),
   [0],
   [⟨6, (293/840), (7/20), (1/4), (1211962269/5000000000), (4047221269/2000000000), (-500000000000000000000/20236106344487230633833), 2⟩],
   [⟨6, (293/840), (7/20), (1/2), (2477925413/5000000000), (4047221269/2000000000), (3125000000000000000/31618916169897876589), 2⟩],
   (311659740000000/763841295479903)⟩

theorem checked2 : input2.check 18 strip293Cell2 strip293Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨7, (293/840), (7/20), (-1/2), (-4602971327/10000000000), (4047221269/2000000000), (3125000000000000000/31618916169897876589), 2⟩],
   [⟨7, (293/840), (7/20), 0, (192061889/2500000000), (4047221269/2000000000), (1562500000000000000/4516988024271125227), 3⟩],
   (958104988372731232341/954801619349878750000)⟩

theorem checked3 : input3.check 18 strip293Cell3 strip293Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip293Box0.domain 18)
  | 0 => some ⟨strip293Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip293Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip293Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip293Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip293Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip293
