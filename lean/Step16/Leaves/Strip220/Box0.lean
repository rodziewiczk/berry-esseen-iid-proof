module

public import Step16.CountPlacement.Strip220

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip220

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(55/64),
   [(5/4)],
   [⟨4, (11/42), (221/840), (-3/4), (-3391396637/5000000000), (2201568383/1250000000), (-10075000000/18493174413), 3⟩],
   [⟨4, (11/42), (221/840), (-1/2), (-28253607/62500000), (2201568383/1250000000), (-7450000000/18493174413), 3⟩],
   (-10611886026802651395828888375489759939/8193757369874267427500000000000000000)⟩

theorem checked0 : input0.check 16 strip220Cell0 strip220Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨4, (11/42), (221/840), (-1/2), (-28253607/62500000), (2201568383/1250000000), (-7450000000/18493174413), 3⟩],
   [⟨4, (11/42), (221/840), (-3/8), (-133484663/400000000), (2201568383/1250000000), (-6137500000/18493174413), 2⟩],
   (-3561572505262500000/3277502947949706971)⟩

theorem checked1 : input1.check 16 strip220Cell1 strip220Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [(3/2)],
   [⟨4, (11/42), (221/840), (-3/8), (-133484663/400000000), (2201568383/1250000000), (-6137500000/18493174413), 2⟩],
   [⟨4, (11/42), (221/840), (-5/16), (-68361869/250000000), (2201568383/1250000000), (-5481250000/18493174413), 2⟩],
   (-3258101734902421875/3277502947949706971)⟩

theorem checked2 : input2.check 16 strip220Cell2 strip220Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (11/42), (221/840), (-5/16), (-68361869/250000000), (2201568383/1250000000), (-5481250000/18493174413), 2⟩],
   [⟨4, (11/42), (221/840), (-1/4), (-425092337/2000000000), (2201568383/1250000000), (-4825000000/18493174413), 2⟩],
   (-2887013275961484375/3277502947949706971)⟩

theorem checked3 : input3.check 16 strip220Cell3 strip220Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (11/42), (221/840), (-1/4), (-425092337/2000000000), (2201568383/1250000000), (-4825000000/18493174413), 2⟩],
   [⟨4, (11/42), (221/840), 0, (3594213/100000000), (2201568383/1250000000), (-2200000000/18493174413), 2⟩],
   (-58830977250868298745767337/81937573698742674275000000)⟩

theorem checked4 : input4.check 16 strip220Cell4 strip220Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip220Box0.domain 16)
  | 0 => some ⟨strip220Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip220Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip220Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip220Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip220Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip220Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip220
