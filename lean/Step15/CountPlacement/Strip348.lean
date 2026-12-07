module

public import Step15.Cover.Strip348

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip348Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(29/70), (349/840)⟩, ⟨(-1/2), 0⟩, strip348From0.certified 0 (by decide +kernel)⟩

def strip348Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(29/70), (349/840)⟩, ⟨0, (1/2)⟩, strip348From0.certified 1 (by decide +kernel)⟩

def strip348Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(29/70), (349/840)⟩, ⟨0, (1/2)⟩, strip348From0.certified 2 (by decide +kernel)⟩

def strip348Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(29/70), (349/840)⟩, ⟨(-1/2), 0⟩, strip348From0.certified 3 (by decide +kernel)⟩

def strip348Box0 : CountCover :=
  ⟨⟨⟨(29/70), (349/840)⟩, ⟨(-116539/100000), (41541/100000)⟩, (1737/25000), (47397/50000), (8491/25000), (22881/50000), (847/12500), (1737/25000), (876621195139/840000000000), ⟨(4925982757/10000000000), (2487406911/5000000000)⟩, ⟨(-289879914001029/500000000000000), (103329370489851/500000000000000)⟩⟩,
   [⟨⟨(29/70), (349/840)⟩, [strip348Cell0, strip348Cell1]⟩]⟩

theorem strip348Box0_checked : strip348Box0.check 15 = true := by decide +kernel

def strip348Box1 : CountCover :=
  ⟨⟨⟨(29/70), (349/840)⟩, ⟨(2077/5000), (20357/25000)⟩, (197/5000), (96977/100000), (31021/100000), (42279/100000), (1917/50000), (197/5000), (876621195139/840000000000), ⟨(4925982757/10000000000), (4954617971/10000000000)⟩, ⟨(10231266186289/50000000000000), (100861158035647/250000000000000)⟩⟩,
   [⟨⟨(29/70), (349/840)⟩, [strip348Cell2, strip348Cell3]⟩]⟩

theorem strip348Box1_checked : strip348Box1.check 15 = true := by decide +kernel

def strip348Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip348Box0, strip348Box0_checked⟩,
   ⟨strip348Box1, strip348Box1_checked⟩]

end Sharp.Step15.CountPlacement
