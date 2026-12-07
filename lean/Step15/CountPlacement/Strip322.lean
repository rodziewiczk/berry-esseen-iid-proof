module

public import Step15.Cover.Strip322

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip322Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(23/60), (323/840)⟩, ⟨0, (1/2)⟩, strip322From0.certified 0 (by decide +kernel)⟩

def strip322Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(23/60), (323/840)⟩, ⟨0, (1/2)⟩, strip322From0.certified 1 (by decide +kernel)⟩

def strip322Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(23/60), (323/840)⟩, ⟨(-1/2), 0⟩, strip322From0.certified 2 (by decide +kernel)⟩

def strip322Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(23/60), (323/840)⟩, ⟨(-1/2), 0⟩, strip322From0.certified 3 (by decide +kernel)⟩

def strip322Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(23/60), (323/840)⟩, ⟨0, (1/2)⟩, strip322From0.certified 4 (by decide +kernel)⟩

def strip322Box0 : CountCover :=
  ⟨⟨⟨(23/60), (323/840)⟩, ⟨(-17877/12500), (-38197/50000)⟩, (4553/50000), (23381/25000), (371/1000), (26447/50000), (4553/50000), (8481/100000), (1299128675303/1200000000000), ⟨(303874003/625000000), (1231705921/2500000000)⟩, ⟨(-22019206749717/31250000000000), (-11607075292591/31250000000000)⟩⟩,
   [⟨⟨(23/60), (323/840)⟩, [strip322Cell0]⟩]⟩

theorem strip322Box0_checked : strip322Box0.check 15 = true := by decide +kernel

def strip322Box1 : CountCover :=
  ⟨⟨⟨(23/60), (323/840)⟩, ⟨(-15279/20000), (20333/50000)⟩, (2699/25000), (92133/100000), (36811/100000), (1668/3125), (2699/25000), (10093/100000), (1299128675303/1200000000000), ⟨(303874003/625000000), (4938244453/10000000000)⟩, ⟨(-75451436997387/200000000000000), (100409324462849/500000000000000)⟩⟩,
   [⟨⟨(23/60), (323/840)⟩, [strip322Cell1, strip322Cell2]⟩]⟩

theorem strip322Box1_checked : strip322Box1.check 15 = true := by decide +kernel

def strip322Box2 : CountCover :=
  ⟨⟨⟨(23/60), (323/840)⟩, ⟨(8133/20000), (23691/25000)⟩, (1549/25000), (95403/100000), (8197/25000), (48749/100000), (1549/25000), (2923/50000), (1299128675303/1200000000000), ⟨(303874003/625000000), (4907096047/10000000000)⟩, ⟨(2471407266399/12500000000000), (116254012449477/250000000000000)⟩⟩,
   [⟨⟨(23/60), (323/840)⟩, [strip322Cell3, strip322Cell4]⟩]⟩

theorem strip322Box2_checked : strip322Box2.check 15 = true := by decide +kernel

def strip322Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip322Box0, strip322Box0_checked⟩,
   ⟨strip322Box1, strip322Box1_checked⟩,
   ⟨strip322Box2, strip322Box2_checked⟩]

end Sharp.Step15.CountPlacement
