module

public import Eighteen.Cover.Strip323

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip323Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(323/840), (27/70)⟩, ⟨0, (1/2)⟩, strip323From0.certified 0 (by decide +kernel)⟩

def strip323Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(323/840), (27/70)⟩, ⟨(-1/2), 0⟩, strip323From0.certified 1 (by decide +kernel)⟩

def strip323Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(323/840), (27/70)⟩, ⟨0, (1/2)⟩, strip323From0.certified 2 (by decide +kernel)⟩

def strip323Box0 : CountCover :=
  ⟨⟨⟨(323/840), (27/70)⟩, ⟨(-15829/12500), (9567/10000)⟩, (4143/50000), (47433/50000), (1034/3125), (2429/5000), (4143/50000), (489/6250), (47287550759/43750000000), ⟨(4864825273/10000000000), (4914693367/10000000000)⟩, ⟨(-77794681306243/125000000000000), (47018871442089/100000000000000)⟩⟩,
   [⟨⟨(323/840), (27/70)⟩, [strip323Cell0, strip323Cell1, strip323Cell2]⟩]⟩

theorem strip323Box0_checked : strip323Box0.check 18 = true := by decide +kernel

def strip323Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip323Box0, strip323Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
