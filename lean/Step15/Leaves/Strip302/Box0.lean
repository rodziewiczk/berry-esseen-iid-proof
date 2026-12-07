module

public import Step15.CountPlacement.Strip302

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip302

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (151/420), (101/280), (-1/2), (-489058699/1000000000), (18598366453/10000000000), (-21250000000000000000000/43396188387839457171827), 3⟩],
   [⟨5, (151/420), (121/336), 0, 0, (4647916057/2500000000), (-14062500000000000000000/65070824794988954528419), 2⟩, ⟨5, (121/336), (101/280), 0, 0, (18598366453/10000000000), (-28750000000000000000000/130188565163518371515481), 2⟩],
   (-270258431471436823754760649861565384529/434248981806969927958750000000000000000)⟩

theorem checked0 : input0.check 15 strip302Cell0 strip302Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [(-1/4), (10937/8192)],
   [⟨5, (151/420), (121/336), 0, 0, (4647916057/2500000000), (-14062500000000000000000/65070824794988954528419), 2⟩, ⟨5, (121/336), (101/280), 0, 0, (18598366453/10000000000), (-28750000000000000000000/130188565163518371515481), 2⟩],
   [⟨5, (151/420), (101/280), (1/2), (2498769501/5000000000), (18598366453/10000000000), (19531250000000000000/406839266220821467131), 2⟩],
   (-342364051370977442548863723/555838696712921507787200000)⟩

theorem checked1 : input1.check 15 strip302Cell1 strip302Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip302Box0.domain 15)
  | 0 => some ⟨strip302Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip302Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip302Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip302
