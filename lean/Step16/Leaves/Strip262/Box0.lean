module

public import Step16.CountPlacement.Strip262

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip262

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨5, (131/420), (263/840), (-13/16), (-1957757171/2500000000), (2318763733/1250000000), (-8631250000/19477615353), 3⟩],
   [⟨5, (131/420), (263/840), (-3/4), (-3624838287/5000000000), (2318763733/1250000000), (-7975000000/19477615353), 3⟩],
   (-225327164700862297050638292890849942127/179000312453837573285875000000000000000)⟩

theorem checked0 : input0.check 16 strip262Cell0 strip262Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨5, (131/420), (263/840), (-3/4), (-3624838287/5000000000), (2318763733/1250000000), (-7975000000/19477615353), 3⟩],
   [⟨5, (131/420), (263/840), (-1/2), (-2424649679/5000000000), (2318763733/1250000000), (-5350000000/19477615353), 2⟩],
   (-52043013072225000000/62260978244813068969)⟩

theorem checked1 : input1.check 16 strip262Cell1 strip262Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (131/420), (263/840), (-1/2), (-2424649679/5000000000), (2318763733/1250000000), (-5350000000/19477615353), 2⟩],
   [⟨5, (131/420), (263/840), 0, (17955393/1000000000), (2318763733/1250000000), (-100000000/19477615353), 2⟩],
   (-11398124630643499305621603/17900031245383757328587500)⟩

theorem checked2 : input2.check 16 strip262Cell2 strip262Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip262Box0.domain 16)
  | 0 => some ⟨strip262Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip262Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip262Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip262Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip262
