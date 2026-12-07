module

public import Step15.Cover.Strip343

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip343Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(49/120), (43/105)⟩, ⟨0, (1/2)⟩, strip343From0.certified 0 (by decide +kernel)⟩

def strip343Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(49/120), (43/105)⟩, ⟨(-1/2), 0⟩, strip343From0.certified 1 (by decide +kernel)⟩

def strip343Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(49/120), (43/105)⟩, ⟨0, (1/2)⟩, strip343From0.certified 2 (by decide +kernel)⟩

def strip343Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(49/120), (43/105)⟩, ⟨0, (1/2)⟩, strip343From0.certified 3 (by decide +kernel)⟩

def strip343Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(49/120), (43/105)⟩, ⟨(-1/2), 0⟩, strip343From0.certified 4 (by decide +kernel)⟩

def strip343Box0 : CountCover :=
  ⟨⟨⟨(49/120), (43/105)⟩, ⟨(-8113/6250), (41541/100000)⟩, (2121/25000), (93791/100000), (18121/50000), (24623/50000), (1679/20000), (2121/25000), (1102582540849/1050000000000), ⟨(2457627017/5000000000), (2487318129/5000000000)⟩, ⟨(-20179611980577/31250000000000), (103325682396789/500000000000000)⟩⟩,
   [⟨⟨(49/120), (43/105)⟩, [strip343Cell0, strip343Cell1, strip343Cell2]⟩]⟩

theorem strip343Box0_checked : strip343Box0.check 15 = true := by decide +kernel

def strip343Box1 : CountCover :=
  ⟨⟨⟨(49/120), (43/105)⟩, ⟨(2077/5000), (83871/100000)⟩, (859/20000), (96693/100000), (6253/20000), (4353/10000), (2121/50000), (859/20000), (1102582540849/1050000000000), ⟨(2457627017/5000000000), (989297513/2000000000)⟩, ⟨(5104491314309/25000000000000), (82973371712823/200000000000000)⟩⟩,
   [⟨⟨(49/120), (43/105)⟩, [strip343Cell3, strip343Cell4]⟩]⟩

theorem strip343Box1_checked : strip343Box1.check 15 = true := by decide +kernel

def strip343Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip343Box0, strip343Box0_checked⟩,
   ⟨strip343Box1, strip343Box1_checked⟩]

end Sharp.Step15.CountPlacement
