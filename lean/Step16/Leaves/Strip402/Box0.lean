module

public import Step16.CountPlacement.Strip402

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip402

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨7, (67/140), (23/48), 0, 0, (4995657837/2500000000), (-1250000000/3746743377), 2⟩, ⟨7, (23/48), (403/840), 0, 0, (3996722013/2000000000), (-8875000000/26228488209), 2⟩],
   [⟨7, (67/140), (403/840), (1/2), (5189928717/10000000000), (3996722013/2000000000), (-2312500000/26228488209), 2⟩],
   (-10175129919569997066780120244357372509/41118402729542824636000000000000000000)⟩

theorem checked0 : input0.check 16 strip402Cell0 strip402Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨8, (67/140), (403/840), (-1/2), (-39788811/80000000), (3996722013/2000000000), (-2312500000/26228488209), 2⟩],
   [⟨8, (67/140), (403/840), 0, (83689849/5000000000), (3996722013/2000000000), (68000000000000000000000/419655811428104913952857), 2⟩],
   (39767695946166531/88363584088000000)⟩

theorem checked1 : input1.check 16 strip402Cell1 strip402Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip402Box0.domain 16)
  | 0 => some ⟨strip402Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip402Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip402Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip402
