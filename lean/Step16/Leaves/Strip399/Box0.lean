module

public import Step16.CountPlacement.Strip399

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip399

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨7, (19/40), (799/1680), 0, 0, (9988081049/5000000000), (-8000000000/26218712751), 2⟩, ⟨7, (799/1680), (10/21), 0, 0, (9988655697/5000000000), (-4062500000/13110110601), 2⟩],
   [⟨7, (19/40), (10/21), (1/2), (5138109709/10000000000), (9988655697/5000000000), (-781250000/13110110601), 2⟩],
   (-686980519667005104225329880214539/4368317669852460868750000000000000)⟩

theorem checked0 : input0.check 16 strip399Cell0 strip399Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨8, (19/40), (10/21), (-1/2), (-2476016283/5000000000), (9988655697/5000000000), (-781250000/13110110601), 2⟩],
   [⟨8, (19/40), (10/21), 0, (210319449/10000000000), (9988655697/5000000000), (80000000000000000000000/419523539316104880884829), 2⟩],
   (48203829963605313/103776285891250000)⟩

theorem checked1 : input1.check 16 strip399Cell1 strip399Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip399Box0.domain 16)
  | 0 => some ⟨strip399Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip399Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip399Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip399
