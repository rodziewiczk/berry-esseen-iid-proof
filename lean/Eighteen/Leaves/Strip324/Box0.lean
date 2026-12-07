module

public import Eighteen.CountPlacement.Strip324

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip324

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨6, (27/70), (65/168), 0, (562637/50000000), (2582927847/1250000000), (-1500000000000000000000/3214310209064297314867), 3⟩],
   [⟨6, (27/70), (65/168), (1/2), (5253998389/10000000000), (2582927847/1250000000), (-6500000000000000000000/28928791881578675833803), 2⟩],
   (-1439998071390799692552695168041403063/2028592654605485932500000000000000000)⟩

theorem checked0 : input0.check 18 strip324Cell0 strip324Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (27/70), (65/168), (-1/2), (-5118970633/10000000000), (2582927847/1250000000), (-6500000000000000000000/28928791881578675833803), 2⟩],
   [⟨7, (27/70), (649/1680), 0, 0, (4131508471/2000000000), (10156250000000000000/451883739081631074911), 2⟩, ⟨7, (649/1680), (65/168), 0, 0, (2582927847/1250000000), (976562500000000000/56501546655322639409), 2⟩],
   (19947500000/201833038413)⟩

theorem checked1 : input1.check 18 strip324Cell1 strip324Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (27/70), (649/1680), 0, 0, (4131508471/2000000000), (10156250000000000000/451883739081631074911), 2⟩, ⟨7, (649/1680), (65/168), 0, 0, (2582927847/1250000000), (976562500000000000/56501546655322639409), 2⟩],
   [⟨7, (27/70), (65/168), (1/2), (2471505011/5000000000), (2582927847/1250000000), (14648437500000000000/56501546655322639409), 3⟩],
   (870510134768338393/1076442871536000000)⟩

theorem checked2 : input2.check 18 strip324Cell2 strip324Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip324Box0.domain 18)
  | 0 => some ⟨strip324Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip324Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip324Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip324Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip324
