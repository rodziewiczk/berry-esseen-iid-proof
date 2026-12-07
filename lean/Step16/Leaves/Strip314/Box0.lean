module

public import Step16.CountPlacement.Strip314

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip314

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(71/64),
   [0],
   [⟨5, (157/420), (3/8), (1/4), (2759852707/10000000000), (4841229183/2500000000), (-937500000/2420614591), 3⟩],
   [⟨5, (157/420), (3/8), (1/2), (5400068021/10000000000), (4841229183/2500000000), (-625000000/2420614591), 2⟩],
   (-32292516569762065813594008693861285419/42854823533899268801875000000000000000)⟩

theorem checked0 : input0.check 16 strip314Cell0 strip314Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (157/420), (3/8), (-1/2), (-2532916231/5000000000), (4841229183/2500000000), (-625000000/2420614591), 2⟩],
   [⟨6, (157/420), (629/1680), 0, 0, (19358753521/10000000000), (2000000000000000000000/406533824004101633456001), 2⟩, ⟨6, (629/1680), (3/8), 0, 0, (4841229183/2500000000), 0, 2⟩],
   (6702360000000/199771628954033)⟩

theorem checked1 : input1.check 16 strip314Cell1 strip314Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (157/420), (629/1680), 0, 0, (19358753521/10000000000), (2000000000000000000000/406533824004101633456001), 2⟩, ⟨6, (629/1680), (3/8), 0, 0, (4841229183/2500000000), 0, 2⟩],
   [⟨6, (157/420), (3/8), (1/2), (4993961433/10000000000), (4841229183/2500000000), (5000000000000000000000/19364916732004841229183), 3⟩],
   (32515982223368997087/99885814477016500000)⟩

theorem checked2 : input2.check 16 strip314Cell2 strip314Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip314Box0.domain 16)
  | 0 => some ⟨strip314Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip314Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip314Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip314Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip314
