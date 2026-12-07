module

public import Seventeen.CountPlacement.Strip328

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip328

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨6, (41/105), (219/560), 0, 0, (804814277/400000000), (-2062500000000000000000/6401931747866899717459), 2⟩, ⟨6, (219/560), (47/120), 0, 0, (4025163903/2000000000), (-3950000000000000000000/12075491707912156310193), 2⟩],
   [⟨6, (41/105), (47/120), (1/2), (1004355071/2000000000), (4025163903/2000000000), (-50000000000000000000/635552195153271384747), 2⟩],
   (-1965843292864886661698718163142457/8982012138323297920000000000000000)⟩

theorem checked0 : input0.check 17 strip328Cell0 strip328Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (41/105), (47/120), (-1/2), (-1252907229/2500000000), (4025163903/2000000000), (-50000000000000000000/635552195153271384747), 2⟩],
   [⟨7, (41/105), (47/120), 0, (171520271/10000000000), (4025163903/2000000000), (640625000000000000000/3773591159496546382029), 2⟩],
   (248720390625/400042809454)⟩

theorem checked1 : input1.check 17 strip328Cell1 strip328Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (41/105), (47/120), 0, (171520271/10000000000), (4025163903/2000000000), (640625000000000000000/3773591159496546382029), 2⟩],
   [⟨7, (41/105), (47/120), (1/2), (2566621207/5000000000), (4025163903/2000000000), (1578125000000000000000/3773591159496546382029), 3⟩],
   (16599041510230271169/20482191844044800000)⟩

theorem checked2 : input2.check 17 strip328Cell2 strip328Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip328Box0.domain 17)
  | 0 => some ⟨strip328Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip328Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip328Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip328Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip328
