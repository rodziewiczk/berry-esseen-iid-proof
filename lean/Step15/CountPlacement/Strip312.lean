module

public import Step15.Cover.Strip312

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip312Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(13/35), (313/840)⟩, ⟨(-1/2), 0⟩, strip312From0.certified 0 (by decide +kernel)⟩

def strip312Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(13/35), (313/840)⟩, ⟨0, (1/2)⟩, strip312From0.certified 1 (by decide +kernel)⟩

def strip312Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(13/35), (313/840)⟩, ⟨0, (1/4)⟩, strip312From0.certified 2 (by decide +kernel)⟩

def strip312Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(13/35), (313/840)⟩, ⟨(1/4), (1/2)⟩, strip312From0.certified 3 (by decide +kernel)⟩

def strip312Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(13/35), (313/840)⟩, ⟨(-1/2), 0⟩, strip312From0.certified 4 (by decide +kernel)⟩

def strip312Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(13/35), (313/840)⟩, ⟨(-1/2), 0⟩, strip312From0.certified 5 (by decide +kernel)⟩

def strip312Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(13/35), (313/840)⟩, ⟨0, (1/2)⟩, strip312From0.certified 6 (by decide +kernel)⟩

def strip312Box0 : CountCover :=
  ⟨⟨⟨(13/35), (313/840)⟩, ⟨(-139501/100000), (-76753/100000)⟩, (4311/50000), (93831/100000), (35501/100000), (26321/50000), (4311/50000), (7747/100000), (9250419044291/8400000000000), ⟨(4831867007/10000000000), (4894099437/10000000000)⟩, ⟨(-682731765560937/1000000000000000), (-370860288388271/1000000000000000)⟩⟩,
   [⟨⟨(13/35), (313/840)⟩, [strip312Cell0, strip312Cell1]⟩]⟩

theorem strip312Box0_checked : strip312Box0.check 15 = true := by decide +kernel

def strip312Box1 : CountCover :=
  ⟨⟨⟨(13/35), (313/840)⟩, ⟨(-38377/50000), (40427/100000)⟩, (398/3125), (2842/3125), (19371/50000), (2281/4000), (398/3125), (11409/100000), (9250419044291/8400000000000), ⟨(4831867007/10000000000), (2461019909/5000000000)⟩, ⟨(-94446561047693/250000000000000), (99491651861143/500000000000000)⟩⟩,
   [⟨⟨(13/35), (313/840)⟩, [strip312Cell2, strip312Cell3, strip312Cell4]⟩]⟩

theorem strip312Box1_checked : strip312Box1.check 15 = true := by decide +kernel

def strip312Box2 : CountCover :=
  ⟨⟨⟨(13/35), (313/840)⟩, ⟨(20213/50000), (50063/50000)⟩, (1441/20000), (47393/50000), (3379/10000), (1599/3125), (1441/20000), (261/4000), (9250419044291/8400000000000), ⟨(4831867007/10000000000), (195377553/400000000)⟩, ⟨(97666527812491/500000000000000), (9781186435839/20000000000000)⟩⟩,
   [⟨⟨(13/35), (313/840)⟩, [strip312Cell5, strip312Cell6]⟩]⟩

theorem strip312Box2_checked : strip312Box2.check 15 = true := by decide +kernel

def strip312Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip312Box0, strip312Box0_checked⟩,
   ⟨strip312Box1, strip312Box1_checked⟩,
   ⟨strip312Box2, strip312Box2_checked⟩]

end Sharp.Step15.CountPlacement
