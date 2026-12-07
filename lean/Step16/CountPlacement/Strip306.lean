module

public import Step16.Cover.Strip306

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip306Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(51/140), (307/840)⟩, ⟨0, (1/8)⟩, strip306From0.certified 0 (by decide +kernel)⟩

def strip306Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(51/140), (307/840)⟩, ⟨(1/8), (1/4)⟩, strip306From0.certified 1 (by decide +kernel)⟩

def strip306Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(51/140), (307/840)⟩, ⟨(1/4), (1/2)⟩, strip306From0.certified 2 (by decide +kernel)⟩

def strip306Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(51/140), (307/840)⟩, ⟨(-1/2), 0⟩, strip306From0.certified 3 (by decide +kernel)⟩

def strip306Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(51/140), (307/840)⟩, ⟨0, (1/4)⟩, strip306From0.certified 4 (by decide +kernel)⟩

def strip306Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(51/140), (307/840)⟩, ⟨0, (1/2)⟩, strip306From0.certified 5 (by decide +kernel)⟩

def strip306Box0 : CountCover :=
  ⟨⟨⟨(51/140), (307/840)⟩, ⟨(-158769/100000), (37339/100000)⟩, (2703/20000), (91187/100000), (3961/10000), (58117/100000), (2703/20000), (1177/10000), (779409913503/700000000000), ⟨(1203073233/2500000000), (2451276299/5000000000)⟩, ⟨(-389186686715931/500000000000000), (91528205728361/500000000000000)⟩⟩,
   [⟨⟨(51/140), (307/840)⟩, [strip306Cell0, strip306Cell1, strip306Cell2, strip306Cell3, strip306Cell4]⟩]⟩

theorem strip306Box0_checked : strip306Box0.check 16 = true := by decide +kernel

def strip306Box1 : CountCover :=
  ⟨⟨⟨(51/140), (307/840)⟩, ⟨(18669/50000), (25133/25000)⟩, (7429/100000), (19/20), (6661/20000), (51611/100000), (7429/100000), (6591/100000), (779409913503/700000000000), ⟨(1203073233/2500000000), (4863604319/10000000000)⟩, ⟨(22460174186877/125000000000000), (122236967349427/250000000000000)⟩⟩,
   [⟨⟨(51/140), (307/840)⟩, [strip306Cell5]⟩]⟩

theorem strip306Box1_checked : strip306Box1.check 16 = true := by decide +kernel

def strip306Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip306Box0, strip306Box0_checked⟩,
   ⟨strip306Box1, strip306Box1_checked⟩]

end Sharp.Step16.CountPlacement
