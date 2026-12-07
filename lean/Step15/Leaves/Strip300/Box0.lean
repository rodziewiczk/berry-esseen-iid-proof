module

public import Step15.CountPlacement.Strip300

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip300

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (5/14), (43/120), (-1/2), (-2452987839/5000000000), (18571371337/10000000000), (-437500000000000000000/928568566792647420211), 3⟩],
   [⟨5, (5/14), (601/1680), 0, 0, (2320568107/1250000000), (-2562500000000000000000/12995181397895730185663), 2⟩, ⟨5, (601/1680), (43/120), 0, 0, (18571371337/10000000000), (-187500000000000000000/928568566792647420211), 2⟩],
   (-33816769652821690221820567124670939561015930099/58126372402322500000000000000000000000000000000)⟩

theorem checked0 : input0.check 15 strip300Cell0 strip300Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (1789255899137487/5000000000000000), (43/120), 0, (26029551/10000000000), (18571371337/10000000000), (-187500000000000000000/928568566792647420211), 2⟩],
   [⟨5, (1789255899137487/5000000000000000), (43/120), (1/4), (2557219383/10000000000), (18571371337/10000000000), (-62500000000000000000/928568566792647420211), 2⟩],
   (-13761234766183082208626685367801126252779173836059/22261791555179263212181271226473771347754666500000)⟩

theorem checked1 : input1.check 15 strip300Cell1 strip300Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip300Box0.domain 15)
  | 0 => some ⟨strip300Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip300Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip300Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip300
