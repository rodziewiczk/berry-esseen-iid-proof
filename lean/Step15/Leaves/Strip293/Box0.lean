module

public import Step15.CountPlacement.Strip293

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip293

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(19/16),
   [0],
   [⟨4, (293/840), (1746957691460579/5000000000000000), (1/4), (42411943/125000000), (18465525633/10000000000), (-1238591342977171250000/2308190703622065103339), 3⟩],
   [⟨4, (293/840), (1746957691460579/5000000000000000), (1/2), (1214682677/2000000000), (18465525633/10000000000), (-926091342977171250000/2308190703622065103339), 3⟩],
   (-37661198811960280670029697481941688541950000000/32224571372176002810982101616121280726664876021)⟩

theorem checked0 : input0.check 15 strip293Cell0 strip293Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (293/840), (7/20), (-1/2), (-2470589069/5000000000), (9236476601/5000000000), (-2500000000000000000000/6157651067193675498483), 3⟩],
   [⟨5, (293/840), (587/1680), 0, 0, (18465687407/10000000000), (-8437500000000000000000/64629905912218121625857), 2⟩, ⟨5, (587/1680), (7/20), 0, 0, (9236476601/5000000000), (-2500000000000000000000/18472953201581026495449), 2⟩],
   (-676549190180781530382852706630144658274323883987969/1152213865539892836475000000000000000000000000000000)⟩

theorem checked1 : input1.check 15 strip293Cell1 strip293Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip293Box0.domain 15)
  | 0 => some ⟨strip293Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip293Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip293Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip293
