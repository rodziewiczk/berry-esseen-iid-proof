module

public import Step15.CountPlacement.Strip303

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip303

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨6, (101/280), (38/105), (-1/2), (-4683595283/10000000000), (4652919499/2500000000), (31250000000000000000/814260912342258583377), 2⟩],
   [⟨6, (101/280), (38/105), 0, (668828237/10000000000), (4652919499/2500000000), (250000000000000000000/814260912342258583377), 3⟩],
   (61988487588447119/67154053503984375)⟩

theorem checked10 : input10.check 15 strip303Cell10 strip303Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip303Box2.domain 15)
  | 10 => some ⟨strip303Cell10, input10.certify checked10⟩
  | _ => none

theorem covers2 : strip303Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip303
