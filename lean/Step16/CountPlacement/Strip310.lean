module

public import Step16.Cover.Strip310

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip310Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(31/84), (311/840)⟩, ⟨0, (1/4)⟩, strip310From0.certified 0 (by decide +kernel)⟩

def strip310Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(31/84), (311/840)⟩, ⟨(1/4), (1/2)⟩, strip310From0.certified 1 (by decide +kernel)⟩

def strip310Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(31/84), (311/840)⟩, ⟨(-1/2), 0⟩, strip310From0.certified 2 (by decide +kernel)⟩

def strip310Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(31/84), (311/840)⟩, ⟨0, (1/2)⟩, strip310From0.certified 3 (by decide +kernel)⟩

def strip310Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(31/84), (311/840)⟩, ⟨0, (1/2)⟩, strip310From0.certified 4 (by decide +kernel)⟩

def strip310Box0 : CountCover :=
  ⟨⟨⟨(31/84), (311/840)⟩, ⟨(-75559/50000), (7523/20000)⟩, (12193/100000), (91939/100000), (38109/100000), (11169/20000), (12193/100000), (10809/100000), (773654783879/700000000000), ⟨(2412734309/5000000000), (490695907/1000000000)⟩, ⟨(-37076492037013/50000000000000), (3691505308361/20000000000000)⟩⟩,
   [⟨⟨(31/84), (311/840)⟩, [strip310Cell0, strip310Cell1, strip310Cell2, strip310Cell3]⟩]⟩

theorem strip310Box0_checked : strip310Box0.check 16 = true := by decide +kernel

def strip310Box1 : CountCover :=
  ⟨⟨⟨(31/84), (311/840)⟩, ⟨(18807/50000), (113841/100000)⟩, (1919/20000), (46929/50000), (37457/100000), (1107/2000), (1919/20000), (171/2000), (773654783879/700000000000), ⟨(2412734309/5000000000), (2445192851/5000000000)⟩, ⟨(45376294149363/250000000000000), (278363199350691/500000000000000)⟩⟩,
   [⟨⟨(31/84), (311/840)⟩, [strip310Cell4]⟩]⟩

theorem strip310Box1_checked : strip310Box1.check 16 = true := by decide +kernel

def strip310Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip310Box0, strip310Box0_checked⟩,
   ⟨strip310Box1, strip310Box1_checked⟩]

end Sharp.Step16.CountPlacement
