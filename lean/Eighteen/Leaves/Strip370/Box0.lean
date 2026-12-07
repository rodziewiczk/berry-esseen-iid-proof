module

public import Eighteen.CountPlacement.Strip370

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip370

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨7, (37/84), (220695550728653/500000000000000), 0, (118812883/10000000000), (21066964533/10000000000), (-236259956557877000000/526674113314330128201), 3⟩],
   [⟨7, (37/84), (220695550728653/500000000000000), (1/2), (212520477/400000000), (21066964533/10000000000), (-37086652185959000000/175558037771443376067), 2⟩],
   (-22891608112465319656289015186087357361600000/33965880377026862173745408068519539568812277)⟩

theorem checked0 : input0.check 18 strip370Cell0 strip370Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨8, (37/84), (53/120), (-1/2), (-5141637763/10000000000), (21068341179/10000000000), (-250000000000000000000/1170463398674337784829), 2⟩],
   [⟨8, (37/84), (247/560), 0, 0, (329146239/156250000), (26562500000000000000/921609469179571957323), 2⟩, ⟨8, (247/560), (53/120), 0, 0, (21068341179/10000000000), (6250000000000000000/263354264754821083371), 2⟩],
   (335118000000/2877721968577)⟩

theorem checked1 : input1.check 18 strip370Cell1 strip370Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨8, (37/84), (247/560), 0, 0, (329146239/156250000), (26562500000000000000/921609469179571957323), 2⟩, ⟨8, (247/560), (53/120), 0, 0, (21068341179/10000000000), (6250000000000000000/263354264754821083371), 2⟩],
   [⟨8, (37/84), (53/120), (1/2), (4914085879/10000000000), (21068341179/10000000000), (6250000000000000000/23941296795892825761), 3⟩],
   (2623477212292381263/4496440575901562500)⟩

theorem checked2 : input2.check 18 strip370Cell2 strip370Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip370Box0.domain 18)
  | 0 => some ⟨strip370Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip370Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip370Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip370Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip370
