module

public import Step16.CountPlacement.Strip271

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip271

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(37/32),
   [0],
   [⟨4, (271/840), (34/105), (1/4), (128697991/400000000), (4679283237/2500000000), (-12218750000/24566236989), 3⟩],
   [⟨4, (271/840), (34/105), (1/2), (585535233/1000000000), (4679283237/2500000000), (-8937500000/24566236989), 3⟩],
   (-296455546483433399579887271105655950457/266987602134276523493125000000000000000)⟩

theorem checked0 : input0.check 16 strip271Cell0 strip271Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (271/840), (34/105), (-1/2), (-9764039/20000000), (4679283237/2500000000), (-8937500000/24566236989), 3⟩],
   [⟨5, (271/840), (34/105), 0, (43067177/10000000000), (4679283237/2500000000), (-2375000000/24566236989), 2⟩],
   (-4132555275941153330131611/6747504853938988502826250)⟩

theorem checked1 : input1.check 16 strip271Cell1 strip271Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip271Box0.domain 16)
  | 0 => some ⟨strip271Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip271Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip271Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip271
