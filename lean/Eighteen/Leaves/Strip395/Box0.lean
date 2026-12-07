module

public import Eighteen.CountPlacement.Strip395

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip395

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨8, (79/168), (527/1120), 0, 0, (21176339169/10000000000), (-1027343750000000000000/4632324192257507485677), 2⟩, ⟨8, (527/1120), (113/240), 0, 0, (5294270193/2500000000), (-2375000000000000000000/10588540384856287766457), 2⟩, ⟨8, (113/240), (1583/3360), 0, 0, (21177814821/10000000000), (-33625000000000000000000/148244703730734371606559), 2⟩, ⟨8, (1583/3360), (33/70), 0, 0, (5294635329/2500000000), (-34000000000000000000000/148249789180479268170147), 2⟩],
   [⟨8, (79/168), (33/70), (1/2), (2501612949/5000000000), (5294635329/2500000000), (625000000000000000/92656118256382934869), 2⟩],
   (2545200000/44421096427)⟩

theorem checked0 : input0.check 18 strip395Cell0 strip395Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨9, (79/168), (33/70), (-1/2), (-4927108931/10000000000), (5294635329/2500000000), (625000000000000000/92656118256382934869), 2⟩],
   [⟨9, (79/168), (33/70), 0, (10509043/400000000), (5294635329/2500000000), (22500000000000000000/92656118256382934869), 3⟩],
   (8149776746806674/17351990791796875)⟩

theorem checked1 : input1.check 18 strip395Cell1 strip395Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip395Box0.domain 18)
  | 0 => some ⟨strip395Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip395Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip395Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip395
