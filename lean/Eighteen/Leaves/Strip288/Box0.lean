module

public import Eighteen.CountPlacement.Strip288

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip288

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(73/64),
   [0],
   [⟨5, (12/35), (289/840), (1/4), (757044249/2500000000), (10077474123/5000000000), (-22000000000000000000000/47028212566702522374849), 3⟩],
   [⟨5, (12/35), (289/840), (1/2), (5661216413/10000000000), (10077474123/5000000000), (-48500000000000000000000/141084637700107567124547), 3⟩],
   (-21997250551227902126275527166187057/19805100015022024800000000000000000)⟩

theorem checked0 : input0.check 18 strip288Cell0 strip288Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨6, (12/35), (289/840), (-1/2), (-499680347/1000000000), (10077474123/5000000000), (-48500000000000000000000/141084637700107567124547), 3⟩],
   [⟨6, (12/35), (577/1680), 0, 0, (20146640349/10000000000), (-4250000000000000000000/47008827474712600080759), 2⟩, ⟨6, (577/1680), (289/840), 0, 0, (10077474123/5000000000), (-1500000000000000000000/15676070855567507458283), 2⟩],
   (-54385131882812500/189798875143961071)⟩

theorem checked1 : input1.check 18 strip288Cell1 strip288Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨6, (12/35), (577/1680), 0, 0, (20146640349/10000000000), (-4250000000000000000000/47008827474712600080759), 2⟩, ⟨6, (577/1680), (289/840), 0, 0, (10077474123/5000000000), (-1500000000000000000000/15676070855567507458283), 2⟩],
   [⟨6, (12/35), (289/840), (1/4), (615900223/2500000000), (10077474123/5000000000), (2500000000000000000/88177898581149566189), 2⟩],
   (47998671875/327518312283)⟩

theorem checked2 : input2.check 18 strip288Cell2 strip288Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(29/32),
   [0],
   [⟨6, (12/35), (289/840), (1/4), (615900223/2500000000), (10077474123/5000000000), (2500000000000000000/88177898581149566189), 2⟩],
   [⟨6, (12/35), (289/840), (1/2), (2491075549/5000000000), (10077474123/5000000000), (13437500000000000000/88177898581149566189), 2⟩],
   (8727031250/14239926621)⟩

theorem checked3 : input3.check 18 strip288Cell3 strip288Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨7, (12/35), (289/840), (-1/2), (-4429678287/10000000000), (10077474123/5000000000), (13437500000000000000/88177898581149566189), 2⟩],
   [⟨7, (12/35), (289/840), 0, (499706419/5000000000), (10077474123/5000000000), (35312500000000000000/88177898581149566189), 3⟩],
   (791209349033795377/759462753120000000)⟩

theorem checked4 : input4.check 18 strip288Cell4 strip288Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip288Box0.domain 18)
  | 0 => some ⟨strip288Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip288Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip288Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip288Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip288Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip288Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip288
