module

public import Step16.Cover.Strip305

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip305Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(61/168), (51/140)⟩, ⟨0, (1/8)⟩, strip305From0.certified 0 (by decide +kernel)⟩

def strip305Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(61/168), (51/140)⟩, ⟨(1/8), (3/16)⟩, strip305From0.certified 1 (by decide +kernel)⟩

def strip305Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(61/168), (51/140)⟩, ⟨(3/16), (1/4)⟩, strip305From0.certified 2 (by decide +kernel)⟩

def strip305Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(61/168), (51/140)⟩, ⟨(1/4), (1/2)⟩, strip305From0.certified 3 (by decide +kernel)⟩

def strip305Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(61/168), (51/140)⟩, ⟨(-1/2), 0⟩, strip305From0.certified 4 (by decide +kernel)⟩

def strip305Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(5816972327662137/16000000000000000), (51/140)⟩, ⟨0, (1/2)⟩, strip305From0.certified 5 (by decide +kernel)⟩

def strip305Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(61/168), (2910222278251383/8000000000000000)⟩, ⟨(-1/2), 0⟩, strip305From0.certified 6 (by decide +kernel)⟩

def strip305Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(61/168), (51/140)⟩, ⟨0, (1/2)⟩, strip305From0.certified 7 (by decide +kernel)⟩

def strip305Box0 : CountCover :=
  ⟨⟨⟨(61/168), (51/140)⟩, ⟨(-16099/10000), (37339/100000)⟩, (13909/100000), (90961/100000), (1251/3125), (14691/25000), (13909/100000), (241/2000), (780887031541/700000000000), ⟨(4808919693/10000000000), (4901782917/10000000000)⟩, ⟨(-78913803180783/100000000000000), (183027672337863/1000000000000000)⟩⟩,
   [⟨⟨(61/168), (5816972327662137/16000000000000000)⟩, [strip305Cell0, strip305Cell1, strip305Cell2, strip305Cell3, strip305Cell4]⟩,
    ⟨⟨(5816972327662137/16000000000000000), (51/140)⟩, [strip305Cell0, strip305Cell1, strip305Cell2, strip305Cell3, strip305Cell4, strip305Cell5]⟩]⟩

theorem strip305Box0_checked : strip305Box0.check 16 = true := by decide +kernel

def strip305Box1 : CountCover :=
  ⟨⟨⟨(61/168), (51/140)⟩, ⟨(18669/50000), (101043/100000)⟩, (7519/100000), (94951/100000), (33411/100000), (25927/50000), (7519/100000), (6647/100000), (780887031541/700000000000), ⟨(4808919693/10000000000), (2430437243/5000000000)⟩, ⟨(89777721748617/500000000000000), (245578670344449/500000000000000)⟩⟩,
   [⟨⟨(61/168), (2910222278251383/8000000000000000)⟩, [strip305Cell6, strip305Cell7]⟩,
    ⟨⟨(2910222278251383/8000000000000000), (51/140)⟩, [strip305Cell7]⟩]⟩

theorem strip305Box1_checked : strip305Box1.check 16 = true := by decide +kernel

def strip305Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip305Box0, strip305Box0_checked⟩,
   ⟨strip305Box1, strip305Box1_checked⟩]

end Sharp.Step16.CountPlacement
