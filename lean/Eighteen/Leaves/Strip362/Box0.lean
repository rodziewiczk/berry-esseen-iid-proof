module

public import Eighteen.CountPlacement.Strip362

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip362

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨7, (181/420), (145/336), 0, 0, (1313341529/625000000), (-3359375000000000000000/9193390701318361156311), 2⟩, ⟨7, (145/336), (121/280), 0, 0, (21016939233/10000000000), (-54500000000000000000000/147118574606836364636139), 2⟩],
   [⟨7, (181/420), (121/280), (1/2), (5091403171/10000000000), (21016939233/10000000000), (-6500000000000000000000/49039524868945454878713), 2⟩],
   (-4766426498254659158364494307252456790539/11775352689608045279395000000000000000000)⟩

theorem checked0 : input0.check 18 strip362Cell0 strip362Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨8, (181/420), (121/280), (-1/2), (-2555308171/5000000000), (21016939233/10000000000), (-6500000000000000000000/49039524868945454878713), 2⟩],
   [⟨8, (181/420), (145/336), 0, 0, (1313341529/625000000), (203125000000000000000/1838678140635336671979), 2⟩, ⟨8, (145/336), (121/280), 0, 0, (21016939233/10000000000), (48437500000000000000/459745545739279767583), 2⟩],
   (28485030000000/71407555899563)⟩

theorem checked1 : input1.check 18 strip362Cell1 strip362Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨8, (181/420), (145/336), 0, 0, (1313341529/625000000), (203125000000000000000/1838678140635336671979), 2⟩, ⟨8, (145/336), (121/280), 0, 0, (21016939233/10000000000), (48437500000000000000/459745545739279767583), 2⟩],
   [⟨8, (181/420), (121/280), (1/2), (198974373/400000000), (21016939233/10000000000), (157812500000000000000/459745545739279767583), 3⟩],
   (221384987101445767887/357037779497815000000)⟩

theorem checked2 : input2.check 18 strip362Cell2 strip362Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip362Box0.domain 18)
  | 0 => some ⟨strip362Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip362Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip362Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip362Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip362
