module

public import Step15.CountPlacement.Strip287

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip287

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨5, (41/120), (12/35), (-3/4), (-909136181/1250000000), (919183311/500000000), (-62500000000000000000000/128685663526799676911943), 3⟩],
   [⟨5, (41/120), (12/35), (-1/2), (-2473734281/5000000000), (919183311/500000000), (-15000000000000000000000/42895221175599892303981), 3⟩],
   (-21735161976088481658312348845629677/21754542599863783518800000000000000)⟩

theorem checked0 : input0.check 15 strip287Cell0 strip287Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (41/120), (12/35), (-1/2), (-2473734281/5000000000), (919183311/500000000), (-15000000000000000000000/42895221175599892303981), 3⟩],
   [⟨5, (41/120), (12/35), 0, (348761/2000000000), (919183311/500000000), (-10000000000000000000000/128685663526799676911943), 2⟩],
   (-13069350612878382626049/21754542599863783518800)⟩

theorem checked1 : input1.check 15 strip287Cell1 strip287Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip287Box0.domain 15)
  | 0 => some ⟨strip287Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip287Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip287Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip287
