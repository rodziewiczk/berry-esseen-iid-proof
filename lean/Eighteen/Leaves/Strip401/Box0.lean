module

public import Eighteen.CountPlacement.Strip401

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip401

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨8, (401/840), (803/1680), 0, 0, (21192614593/10000000000), (-42250000000000000000000/148348302143235904453779), 2⟩, ⟨8, (803/1680), (67/140), 0, 0, (21193712969/10000000000), (-10750000000000000000000/37088997688567459327329), 2⟩],
   [⟨8, (401/840), (67/140), (1/2), (635958669/1250000000), (21193712969/10000000000), (-2000000000000000000000/37088997688567459327329), 2⟩],
   (-37045752083626978743259707213307531029/252647771669341707617187500000000000000)⟩

theorem checked0 : input0.check 18 strip401Cell0 strip401Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨9, (401/840), (67/140), (-1/2), (-4987186631/10000000000), (21193712969/10000000000), (-2000000000000000000000/37088997688567459327329), 2⟩],
   [⟨9, (401/840), (67/140), 0, (3975511/250000000), (21193712969/10000000000), (12500000000000000000/68683329066668189797), 3⟩],
   (242891091809150752359/549558678488421250000)⟩

theorem checked1 : input1.check 18 strip401Cell1 strip401Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip401Box0.domain 18)
  | 0 => some ⟨strip401Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip401Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip401Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip401
