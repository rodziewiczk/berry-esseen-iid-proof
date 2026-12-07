module

public import Eighteen.Cover.Strip270

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip270Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(9/28), (271/840)⟩, ⟨(-1/2), 0⟩, strip270From0.certified 0 (by decide +kernel)⟩

def strip270Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(9/28), (271/840)⟩, ⟨0, (1/8)⟩, strip270From0.certified 1 (by decide +kernel)⟩

def strip270Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(9/28), (541/1680)⟩, ⟨(1/8), (3/16)⟩, strip270From0.certified 2 (by decide +kernel)⟩

def strip270Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(541/1680), (271/840)⟩, ⟨(1/8), (3/16)⟩, strip270From0.certified 3 (by decide +kernel)⟩

def strip270Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(9/28), (271/840)⟩, ⟨(-13/16), (-3/4)⟩, strip270From0.certified 4 (by decide +kernel)⟩

def strip270Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(9/28), (271/840)⟩, ⟨(-3/4), (-1/2)⟩, strip270From0.certified 5 (by decide +kernel)⟩

def strip270Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(9/28), (271/840)⟩, ⟨(-1/2), 0⟩, strip270From0.certified 6 (by decide +kernel)⟩

def strip270Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(9/28), (271/840)⟩, ⟨0, (1/4)⟩, strip270From0.certified 7 (by decide +kernel)⟩

def strip270Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(9/28), (271/840)⟩, ⟨(1/4), (1/2)⟩, strip270From0.certified 8 (by decide +kernel)⟩

def strip270Box0 : CountCover :=
  ⟨⟨⟨(9/28), (271/840)⟩, ⟨(-173653/100000), (130339/100000)⟩, (3233/20000), (91319/100000), (8249/20000), (6427/10000), (3233/20000), (5979/50000), (2023022176727/1680000000000), ⟨(1167562217/2500000000), (476986953/1000000000)⟩, ⟨(-82830215349309/100000000000000), (62170002467067/100000000000000)⟩⟩,
   [⟨⟨(9/28), (541/1680)⟩, [strip270Cell0, strip270Cell1, strip270Cell2, strip270Cell4, strip270Cell5, strip270Cell6, strip270Cell7, strip270Cell8]⟩,
    ⟨⟨(541/1680), (271/840)⟩, [strip270Cell0, strip270Cell1, strip270Cell3, strip270Cell4, strip270Cell5, strip270Cell6, strip270Cell7, strip270Cell8]⟩]⟩

theorem strip270Box0_checked : strip270Box0.check 18 = true := by decide +kernel

def strip270Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip270Box0, strip270Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
