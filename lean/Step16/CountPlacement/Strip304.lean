module

public import Step16.Cover.Strip304

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip304Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(38/105), (1450857313580177/4000000000000000)⟩, ⟨(-1/2), 0⟩, strip304From0.certified 0 (by decide +kernel)⟩

def strip304Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(38/105), (61/168)⟩, ⟨0, (1/8)⟩, strip304From0.certified 1 (by decide +kernel)⟩

def strip304Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(38/105), (29/80)⟩, ⟨(1/8), (5/32)⟩, strip304From0.certified 2 (by decide +kernel)⟩

def strip304Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(38/105), (29/80)⟩, ⟨(-27/32), (-13/16)⟩, strip304From0.certified 3 (by decide +kernel)⟩

def strip304Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(29/80), (61/168)⟩, ⟨(1/8), (5/32)⟩, strip304From0.certified 4 (by decide +kernel)⟩

def strip304Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(29/80), (61/168)⟩, ⟨(5/32), (3/16)⟩, strip304From0.certified 5 (by decide +kernel)⟩

def strip304Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(38/105), (61/168)⟩, ⟨(-13/16), (-3/4)⟩, strip304From0.certified 6 (by decide +kernel)⟩

def strip304Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(38/105), (61/168)⟩, ⟨(-3/4), (-1/2)⟩, strip304From0.certified 7 (by decide +kernel)⟩

def strip304Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(38/105), (61/168)⟩, ⟨(-1/2), 0⟩, strip304From0.certified 8 (by decide +kernel)⟩

def strip304Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(38/105), (61/168)⟩, ⟨(-1/2), 0⟩, strip304From0.certified 9 (by decide +kernel)⟩

def strip304Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(38/105), (61/168)⟩, ⟨0, (1/2)⟩, strip304From0.certified 10 (by decide +kernel)⟩

def strip304Box0 : CountCover :=
  ⟨⟨⟨(38/105), (61/168)⟩, ⟨(-81953/50000), (37339/100000)⟩, (7213/50000), (45331/50000), (8131/20000), (59627/100000), (7213/50000), (777/6250), (1877711103551/1680000000000), ⟨(2402757297/5000000000), (2450884209/5000000000)⟩, ⟨(-200857313580177/250000000000000), (91513565479851/500000000000000)⟩⟩,
   [⟨⟨(38/105), (29/80)⟩, [strip304Cell0, strip304Cell1, strip304Cell2, strip304Cell3, strip304Cell6, strip304Cell7, strip304Cell8]⟩,
    ⟨⟨(29/80), (1450857313580177/4000000000000000)⟩, [strip304Cell0, strip304Cell1, strip304Cell4, strip304Cell5, strip304Cell6, strip304Cell7, strip304Cell8]⟩,
    ⟨⟨(1450857313580177/4000000000000000), (61/168)⟩, [strip304Cell1, strip304Cell4, strip304Cell5, strip304Cell6, strip304Cell7, strip304Cell8]⟩]⟩

theorem strip304Box0_checked : strip304Box0.check 16 = true := by decide +kernel

def strip304Box1 : CountCover :=
  ⟨⟨⟨(38/105), (61/168)⟩, ⟨(18669/50000), (101557/100000)⟩, (1903/25000), (94903/100000), (6703/20000), (26073/50000), (1903/25000), (3351/50000), (1877711103551/1680000000000), ⟨(2402757297/5000000000), (971626649/2000000000)⟩, ⟨(44857075977693/250000000000000), (98675487592493/200000000000000)⟩⟩,
   [⟨⟨(38/105), (61/168)⟩, [strip304Cell9, strip304Cell10]⟩]⟩

theorem strip304Box1_checked : strip304Box1.check 16 = true := by decide +kernel

def strip304Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip304Box0, strip304Box0_checked⟩,
   ⟨strip304Box1, strip304Box1_checked⟩]

end Sharp.Step16.CountPlacement
