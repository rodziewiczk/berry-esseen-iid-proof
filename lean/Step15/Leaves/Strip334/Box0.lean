module

public import Step15.CountPlacement.Strip334

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip334

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(71/64),
   [],
   [⟨5, (167/420), (67/168), 0, (109177403/5000000000), (18964196037/10000000000), (-68750000000000000000000/132749372239983341631089), 3⟩],
   [⟨5, (167/420), (67/168), (1/2), (135131281/250000000), (18964196037/10000000000), (-33750000000000000000000/132749372239983341631089), 2⟩],
   (-1340257550682217811487781576149015687/1815947201182973956168457031250000000)⟩

theorem checked0 : input0.check 15 strip334Cell0 strip334Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (167/420), (67/168), (-1/2), (-5086723723/10000000000), (18964196037/10000000000), (-33750000000000000000000/132749372239983341631089), 2⟩],
   [⟨6, (167/420), (223/560), 0, 0, (18959417253/10000000000), (3906250000000000000/276491501607547119117), 2⟩, ⟨6, (223/560), (67/168), 0, 0, (18964196037/10000000000), (19531250000000000000/2074208941673882824923), 2⟩],
   (-71385413984056357234585641/119009915776727381191456000)⟩

theorem checked1 : input1.check 15 strip334Cell1 strip334Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip334Box0.domain 15)
  | 0 => some ⟨strip334Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip334Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip334Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip334
