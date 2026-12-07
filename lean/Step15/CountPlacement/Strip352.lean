module

public import Step15.Cover.Strip352

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip352Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(44/105), (353/840)⟩, ⟨(-1/2), 0⟩, strip352From0.certified 0 (by decide +kernel)⟩

def strip352Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(44/105), (353/840)⟩, ⟨0, (1/2)⟩, strip352From0.certified 1 (by decide +kernel)⟩

def strip352Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(1258590022107983/3000000000000000), (353/840)⟩, ⟨(-1/2), 0⟩, strip352From0.certified 2 (by decide +kernel)⟩

def strip352Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(44/105), (131142150328447/312500000000000)⟩, ⟨0, (1/2)⟩, strip352From0.certified 3 (by decide +kernel)⟩

def strip352Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(44/105), (353/840)⟩, ⟨(-1/2), 0⟩, strip352From0.certified 4 (by decide +kernel)⟩

def strip352Box0 : CountCover :=
  ⟨⟨⟨(44/105), (353/840)⟩, ⟨(-111693/100000), (8317/20000)⟩, (6393/100000), (23801/25000), (8343/25000), (22181/50000), (769/12500), (6393/100000), (1090687493407/1050000000000), ⟨(4934031941/10000000000), (4978956101/10000000000)⟩, ⟨(-556114543788993/1000000000000000), (41409977892017/200000000000000)⟩⟩,
   [⟨⟨(44/105), (1258590022107983/3000000000000000)⟩, [strip352Cell0, strip352Cell1]⟩,
    ⟨⟨(1258590022107983/3000000000000000), (353/840)⟩, [strip352Cell0, strip352Cell1, strip352Cell2]⟩]⟩

theorem strip352Box0_checked : strip352Box0.check 15 = true := by decide +kernel

def strip352Box1 : CountCover :=
  ⟨⟨⟨(44/105), (353/840)⟩, ⟨(2599/6250), (1589/2000)⟩, (91/2500), (9721/10000), (7707/25000), (41263/100000), (3509/100000), (91/2500), (1090687493407/1050000000000), ⟨(4934031941/10000000000), (1240122739/2500000000)⟩, ⟨(12823549014659/62500000000000), (1970555032271/5000000000000)⟩⟩,
   [⟨⟨(44/105), (131142150328447/312500000000000)⟩, [strip352Cell3, strip352Cell4]⟩,
    ⟨⟨(131142150328447/312500000000000), (353/840)⟩, [strip352Cell4]⟩]⟩

theorem strip352Box1_checked : strip352Box1.check 15 = true := by decide +kernel

def strip352Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip352Box0, strip352Box0_checked⟩,
   ⟨strip352Box1, strip352Box1_checked⟩]

end Sharp.Step15.CountPlacement
