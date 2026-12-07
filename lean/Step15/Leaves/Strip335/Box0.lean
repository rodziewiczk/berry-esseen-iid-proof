module

public import Step15.CountPlacement.Strip335

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip335

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(9/8),
   [],
   [⟨5, (67/168), (2/5), 0, (238689027/10000000000), (9486832981/5000000000), (-2000000000000000000000/3794733191762949112679), 3⟩],
   [⟨5, (67/168), (2/5), (1/2), (678689269/1250000000), (9486832981/5000000000), (-1000000000000000000000/3794733191762949112679), 2⟩],
   (-136011104206049524860071242385249663037/177407368087601803025000000000000000000)⟩

theorem checked0 : input0.check 15 strip335Cell0 strip335Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (67/168), (2/5), (-1/2), (-2544563003/5000000000), (9486832981/5000000000), (-1000000000000000000000/3794733191762949112679), 2⟩],
   [⟨6, (67/168), (671/1680), 0, 0, (18968945599/10000000000), (9765625000000000000/2074728425172171163101), 2⟩, ⟨6, (671/1680), (2/5), 0, 0, (9486832981/5000000000), 0, 2⟩],
   (-724094308877644099131/1210455389936728720000)⟩

theorem checked1 : input1.check 15 strip335Cell1 strip335Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip335Box0.domain 15)
  | 0 => some ⟨strip335Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip335Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip335Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip335
