module

public import Step16.CountPlacement.Strip223

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip223

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨4, (223/840), (4/15), (-3/4), (-674978977/1000000000), (17688665549/10000000000), (-7625000000/13266499161), 3⟩],
   [⟨4, (223/840), (4/15), (-1/2), (-2260308833/5000000000), (17688665549/10000000000), (-5750000000/13266499161), 3⟩],
   (-5679178734502473856165912224829350987/4002592707629944412646484375000000000)⟩

theorem checked0 : input0.check 16 strip223Cell0 strip223Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (223/840), (4/15), (-1/2), (-2260308833/5000000000), (17688665549/10000000000), (-5750000000/13266499161), 3⟩],
   [⟨4, (223/840), (4/15), 0, (318093849/10000000000), (17688665549/10000000000), (-2000000000/13266499161), 2⟩],
   (-3992636378160373581701469/5855221332304375826500000)⟩

theorem checked1 : input1.check 16 strip223Cell1 strip223Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip223Box0.domain 16)
  | 0 => some ⟨strip223Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip223Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip223Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip223
