module

public import Step16.Cover.Strip352

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip352Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(44/105), (353/840)⟩, ⟨0, (1/2)⟩, strip352From0.certified 0 (by decide +kernel)⟩

def strip352Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(44/105), (353/840)⟩, ⟨(-1/2), 0⟩, strip352From0.certified 1 (by decide +kernel)⟩

def strip352Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(44/105), (353/840)⟩, ⟨0, (1/2)⟩, strip352From0.certified 2 (by decide +kernel)⟩

def strip352Box0 : CountCover :=
  ⟨⟨⟨(44/105), (353/840)⟩, ⟨(-108183/100000), (16903/20000)⟩, (5977/100000), (95757/100000), (8109/25000), (2699/6250), (36/625), (5977/100000), (1090687493407/1050000000000), ⟨(4934031941/10000000000), (994733459/2000000000)⟩, ⟨(-107613249794997/200000000000000), (16813979657477/40000000000000)⟩⟩,
   [⟨⟨(44/105), (353/840)⟩, [strip352Cell0, strip352Cell1, strip352Cell2]⟩]⟩

theorem strip352Box0_checked : strip352Box0.check 16 = true := by decide +kernel

def strip352Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip352Box0, strip352Box0_checked⟩]

end Sharp.Step16.CountPlacement
