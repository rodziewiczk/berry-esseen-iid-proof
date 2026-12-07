module

public import Step16.Cover.Strip298

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip298Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(149/420), (299/840)⟩, ⟨(-1/2), 0⟩, strip298From0.certified 0 (by decide +kernel)⟩

def strip298Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(149/420), (299/840)⟩, ⟨0, (1/8)⟩, strip298From0.certified 1 (by decide +kernel)⟩

def strip298Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(149/420), (199/560)⟩, ⟨(1/8), (3/16)⟩, strip298From0.certified 2 (by decide +kernel)⟩

def strip298Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(199/560), (299/840)⟩, ⟨(1/8), (3/16)⟩, strip298From0.certified 3 (by decide +kernel)⟩

def strip298Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(149/420), (299/840)⟩, ⟨(3/16), (1/4)⟩, strip298From0.certified 4 (by decide +kernel)⟩

def strip298Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(149/420), (299/840)⟩, ⟨(1/4), (1/2)⟩, strip298From0.certified 5 (by decide +kernel)⟩

def strip298Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(149/420), (299/840)⟩, ⟨(-3/4), (-1/2)⟩, strip298From0.certified 6 (by decide +kernel)⟩

def strip298Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(149/420), (299/840)⟩, ⟨(-1/2), 0⟩, strip298From0.certified 7 (by decide +kernel)⟩

def strip298Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(149/420), (299/840)⟩, ⟨(-1/2), 0⟩, strip298From0.certified 8 (by decide +kernel)⟩

def strip298Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(149/420), (299/840)⟩, ⟨0, (1/2)⟩, strip298From0.certified 9 (by decide +kernel)⟩

def strip298Box0 : CountCover :=
  ⟨⟨⟨(149/420), (299/840)⟩, ⟨(-167391/100000), (-75421/100000)⟩, (1757/12500), (91063/100000), (256/625), (30381/50000), (1757/12500), (11813/100000), (633331505187/560000000000), ⟨(4784411099/10000000000), (2439442987/5000000000)⟩, ⟨(-408340801036917/500000000000000), (-360845069497679/1000000000000000)⟩⟩,
   [⟨⟨(149/420), (199/560)⟩, [strip298Cell0, strip298Cell1, strip298Cell2, strip298Cell4, strip298Cell5]⟩,
    ⟨⟨(199/560), (299/840)⟩, [strip298Cell0, strip298Cell1, strip298Cell3, strip298Cell4, strip298Cell5]⟩]⟩

theorem strip298Box0_checked : strip298Box0.check 16 = true := by decide +kernel

def strip298Box1 : CountCover :=
  ⟨⟨⟨(149/420), (299/840)⟩, ⟨(-37711/50000), (37339/100000)⟩, (7939/50000), (8981/10000), (20669/50000), (3849/6250), (7939/50000), (6663/50000), (633331505187/560000000000), ⟨(4784411099/10000000000), (978108447/2000000000)⟩, ⟨(-36885447644817/100000000000000), (36521591302533/200000000000000)⟩⟩,
   [⟨⟨(149/420), (299/840)⟩, [strip298Cell6, strip298Cell7]⟩]⟩

theorem strip298Box1_checked : strip298Box1.check 16 = true := by decide +kernel

def strip298Box2 : CountCover :=
  ⟨⟨⟨(149/420), (299/840)⟩, ⟨(18669/50000), (20923/20000)⟩, (8167/100000), (18923/20000), (34083/100000), (53717/100000), (8167/100000), (7009/100000), (633331505187/560000000000), ⟨(4784411099/10000000000), (1210254773/2500000000)⟩, ⟨(89320170807231/500000000000000), (25322160615479/50000000000000)⟩⟩,
   [⟨⟨(149/420), (299/840)⟩, [strip298Cell8, strip298Cell9]⟩]⟩

theorem strip298Box2_checked : strip298Box2.check 16 = true := by decide +kernel

def strip298Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip298Box0, strip298Box0_checked⟩,
   ⟨strip298Box1, strip298Box1_checked⟩,
   ⟨strip298Box2, strip298Box2_checked⟩]

end Sharp.Step16.CountPlacement
