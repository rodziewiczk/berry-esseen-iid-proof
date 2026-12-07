module

public import Eighteen.Cover.Strip259

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip259Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(37/120), (13/42)⟩, ⟨(-1/2), 0⟩, strip259From0.certified 0 (by decide +kernel)⟩

def strip259Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(37/120), (13/42)⟩, ⟨0, (1/16)⟩, strip259From0.certified 1 (by decide +kernel)⟩

def strip259Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(37/120), (173/560)⟩, ⟨(1/16), (1/8)⟩, strip259From0.certified 2 (by decide +kernel)⟩

def strip259Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(173/560), (13/42)⟩, ⟨(1/16), (1/8)⟩, strip259From0.certified 3 (by decide +kernel)⟩

def strip259Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(37/120), (173/560)⟩, ⟨(1/8), (3/16)⟩, strip259From0.certified 4 (by decide +kernel)⟩

def strip259Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(173/560), (13/42)⟩, ⟨(1/8), (5/32)⟩, strip259From0.certified 5 (by decide +kernel)⟩

def strip259Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(173/560), (1039/3360)⟩, ⟨(5/32), (3/16)⟩, strip259From0.certified 6 (by decide +kernel)⟩

def strip259Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(1039/3360), (13/42)⟩, ⟨(5/32), (3/16)⟩, strip259From0.certified 7 (by decide +kernel)⟩

def strip259Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(37/120), (13/42)⟩, ⟨(-13/16), (-3/4)⟩, strip259From0.certified 8 (by decide +kernel)⟩

def strip259Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(37/120), (1037/3360)⟩, ⟨(3/16), (7/32)⟩, strip259From0.certified 9 (by decide +kernel)⟩

def strip259Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(1037/3360), (173/560)⟩, ⟨(3/16), (7/32)⟩, strip259From0.certified 10 (by decide +kernel)⟩

def strip259Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(37/120), (173/560)⟩, ⟨(-25/32), (-3/4)⟩, strip259From0.certified 11 (by decide +kernel)⟩

def strip259Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(173/560), (1039/3360)⟩, ⟨(-13/16), (-25/32)⟩, strip259From0.certified 12 (by decide +kernel)⟩

def strip259Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(1039/3360), (13/42)⟩, ⟨(-13/16), (-25/32)⟩, strip259From0.certified 13 (by decide +kernel)⟩

def strip259Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(173/560), (13/42)⟩, ⟨(-25/32), (-3/4)⟩, strip259From0.certified 14 (by decide +kernel)⟩

def strip259Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(37/120), (13/42)⟩, ⟨(-3/4), (-1/2)⟩, strip259From0.certified 15 (by decide +kernel)⟩

def strip259Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(37/120), (13/42)⟩, ⟨(-1/2), 0⟩, strip259From16.certified 0 (by decide +kernel)⟩

def strip259Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(37/120), (13/42)⟩, ⟨(-1/2), 0⟩, strip259From16.certified 1 (by decide +kernel)⟩

def strip259Cell18 : CountRectangle :=
  ⟨18, 6, ⟨(37/120), (13/42)⟩, ⟨0, (1/2)⟩, strip259From16.certified 2 (by decide +kernel)⟩

def strip259Box0 : CountCover :=
  ⟨⟨⟨(37/120), (13/42)⟩, ⟨(-11243/6250), (-37419/50000)⟩, (8149/50000), (45749/50000), (21239/50000), (33293/50000), (8149/50000), (571/5000), (475726432374491727321896957534913674809567287044323/385170679254423479903496247025621019425835000000000), ⟨(2309025167/5000000000), (1179971571/2500000000)⟩, ⟨(-13266420372753/15625000000000), (-86401412723973/250000000000000)⟩⟩,
   [⟨⟨(37/120), (173/560)⟩, [strip259Cell0, strip259Cell1, strip259Cell2, strip259Cell4, strip259Cell8]⟩,
    ⟨⟨(173/560), (1039/3360)⟩, [strip259Cell0, strip259Cell1, strip259Cell3, strip259Cell5, strip259Cell6, strip259Cell8]⟩,
    ⟨⟨(1039/3360), (13/42)⟩, [strip259Cell0, strip259Cell1, strip259Cell3, strip259Cell5, strip259Cell7, strip259Cell8]⟩]⟩

theorem strip259Box0_checked : strip259Box0.check 18 = true := by decide +kernel

def strip259Box1 : CountCover :=
  ⟨⟨⟨(37/120), (13/42)⟩, ⟨(-74839/100000), (8269/25000)⟩, (3617/20000), (2263/2500), (21417/50000), (13321/20000), (3617/20000), (12597/100000), (1866877779901676254233865870556622575054488958068923/1513039410454185960034744060046281590995360000000000), ⟨(2309025167/5000000000), (118259789/250000000)⟩, ⟨(-8850444348971/25000000000000), (977890195241/6250000000000)⟩⟩,
   [⟨⟨(37/120), (1037/3360)⟩, [strip259Cell9, strip259Cell11, strip259Cell15, strip259Cell16]⟩,
    ⟨⟨(1037/3360), (173/560)⟩, [strip259Cell10, strip259Cell11, strip259Cell15, strip259Cell16]⟩,
    ⟨⟨(173/560), (1039/3360)⟩, [strip259Cell12, strip259Cell14, strip259Cell15, strip259Cell16]⟩,
    ⟨⟨(1039/3360), (13/42)⟩, [strip259Cell13, strip259Cell14, strip259Cell15, strip259Cell16]⟩]⟩

theorem strip259Box1_checked : strip259Box1.check 18 = true := by decide +kernel

def strip259Box2 : CountCover :=
  ⟨⟨⟨(37/120), (13/42)⟩, ⟨(1323/4000), (57817/50000)⟩, (9477/100000), (18981/20000), (221/625), (60051/100000), (9477/100000), (3419/50000), (86696077441/70000000000), ⟨(2309025167/5000000000), (4679570717/10000000000)⟩, ⟨(3054840295941/20000000000000), (270558740144789/500000000000000)⟩⟩,
   [⟨⟨(37/120), (13/42)⟩, [strip259Cell17, strip259Cell18]⟩]⟩

theorem strip259Box2_checked : strip259Box2.check 18 = true := by decide +kernel

def strip259Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip259Box0, strip259Box0_checked⟩,
   ⟨strip259Box1, strip259Box1_checked⟩,
   ⟨strip259Box2, strip259Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
