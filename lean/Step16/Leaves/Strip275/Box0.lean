module

public import Step16.CountPlacement.Strip275

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip275

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(75/64),
   [0],
   [⟨4, (55/168), (65585646320323/200000000000000), (1/4), (431277169/1250000000), (18778340993/10000000000), (-12460646320323/23472926240000), 3⟩],
   [⟨4, (55/168), (65585646320323/200000000000000), (1/2), (6108601937/10000000000), (18778340993/10000000000), (-9335646320323/23472926240000), 3⟩],
   (-47185020788312415332320215608168657408000/38194356875353533571854241912491361367921)⟩

theorem checked0 : input0.check 16 strip275Cell0 strip275Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (55/168), (23/70), (-1/2), (-1219378787/2500000000), (2348468889/1250000000), (-13250000000/32878564439), 3⟩],
   [⟨5, (55/168), (23/70), 0, (4128449/10000000000), (2348468889/1250000000), (-4500000000/32878564439), 2⟩],
   (-4908595303952138354619533183073047337240540088503/8170994498646694814224243164062500000000000000000)⟩

theorem checked1 : input1.check 16 strip275Cell1 strip275Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip275Box0.domain 16)
  | 0 => some ⟨strip275Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip275Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip275Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip275
