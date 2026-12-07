module

public import Eighteen.Cover.Strip304

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip304Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(38/105), (61/168)⟩, ⟨(-1/2), 0⟩, strip304From0.certified 0 (by decide +kernel)⟩

def strip304Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(38/105), (61/168)⟩, ⟨0, (1/2)⟩, strip304From0.certified 1 (by decide +kernel)⟩

def strip304Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(38/105), (61/168)⟩, ⟨(-1/2), 0⟩, strip304From0.certified 2 (by decide +kernel)⟩

def strip304Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(38/105), (61/168)⟩, ⟨0, (1/2)⟩, strip304From0.certified 3 (by decide +kernel)⟩

def strip304Box0 : CountCover :=
  ⟨⟨⟨(38/105), (61/168)⟩, ⟨(-141463/100000), (26469/25000)⟩, (10487/100000), (93807/100000), (4369/12500), (6661/12500), (10487/100000), (9147/100000), (1877711103551/1680000000000), ⟨(2402757297/5000000000), (4869118989/10000000000)⟩, ⟨(-688800179540907/1000000000000000), (128880710519841/250000000000000)⟩⟩,
   [⟨⟨(38/105), (61/168)⟩, [strip304Cell0, strip304Cell1, strip304Cell2, strip304Cell3]⟩]⟩

theorem strip304Box0_checked : strip304Box0.check 18 = true := by decide +kernel

def strip304Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip304Box0, strip304Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
