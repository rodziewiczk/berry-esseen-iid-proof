module

public import Eighteen.Cover.Strip260

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip260Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(13/42), (87/280)⟩, ⟨(-1/2), 0⟩, strip260From0.certified 0 (by decide +kernel)⟩

def strip260Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(13/42), (87/280)⟩, ⟨0, (1/8)⟩, strip260From0.certified 1 (by decide +kernel)⟩

def strip260Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(13/42), (521/1680)⟩, ⟨(1/8), (3/16)⟩, strip260From0.certified 2 (by decide +kernel)⟩

def strip260Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(521/1680), (87/280)⟩, ⟨(1/8), (3/16)⟩, strip260From0.certified 3 (by decide +kernel)⟩

def strip260Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(13/42), (87/280)⟩, ⟨(-13/16), (-3/4)⟩, strip260From0.certified 4 (by decide +kernel)⟩

def strip260Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(13/42), (521/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip260From0.certified 5 (by decide +kernel)⟩

def strip260Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(521/1680), (87/280)⟩, ⟨(-13/16), (-3/4)⟩, strip260From0.certified 6 (by decide +kernel)⟩

def strip260Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(13/42), (87/280)⟩, ⟨(-3/4), (-1/2)⟩, strip260From0.certified 7 (by decide +kernel)⟩

def strip260Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(13/42), (87/280)⟩, ⟨(-1/2), 0⟩, strip260From0.certified 8 (by decide +kernel)⟩

def strip260Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(13/42), (87/280)⟩, ⟨(-1/2), 0⟩, strip260From0.certified 9 (by decide +kernel)⟩

def strip260Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(13/42), (87/280)⟩, ⟨0, (1/2)⟩, strip260From0.certified 10 (by decide +kernel)⟩

def strip260Box0 : CountCover :=
  ⟨⟨⟨(13/42), (87/280)⟩, ⟨(-88277/50000), (-37419/50000)⟩, (15517/100000), (91873/100000), (10413/25000), (4107/6250), (15517/100000), (10957/100000), (78668974900973395993558418289179529621800787269549/63810359842474932616738338595413418529190000000000), ⟨(2311486647/5000000000), (4720079173/10000000000)⟩, ⟨(-416674429154921/500000000000000), (-86493518844093/250000000000000)⟩⟩,
   [⟨⟨(13/42), (521/1680)⟩, [strip260Cell0, strip260Cell1, strip260Cell2, strip260Cell4]⟩,
    ⟨⟨(521/1680), (87/280)⟩, [strip260Cell0, strip260Cell1, strip260Cell3, strip260Cell4]⟩]⟩

theorem strip260Box0_checked : strip260Box0.check 18 = true := by decide +kernel

def strip260Box1 : CountCover :=
  ⟨⟨⟨(13/42), (87/280)⟩, ⟨(-74839/100000), (8269/25000)⟩, (8863/50000), (45341/50000), (42407/100000), (13229/20000), (8863/50000), (12423/100000), (60229408421539049348041969688267479016000529463123/48912421350994233847681718178177304407630000000000), ⟨(2311486647/5000000000), (4733061337/10000000000)⟩, ⟨(-354217577399743/1000000000000000), (39137684195653/250000000000000)⟩⟩,
   [⟨⟨(13/42), (521/1680)⟩, [strip260Cell5, strip260Cell7, strip260Cell8]⟩,
    ⟨⟨(521/1680), (87/280)⟩, [strip260Cell6, strip260Cell7, strip260Cell8]⟩]⟩

theorem strip260Box1_checked : strip260Box1.check 18 = true := by decide +kernel

def strip260Box2 : CountCover :=
  ⟨⟨⟨(13/42), (87/280)⟩, ⟨(1323/4000), (115163/100000)⟩, (9417/100000), (23731/25000), (35239/100000), (29913/50000), (9417/100000), (853/12500), (98820295243/80000000000), ⟨(2311486647/5000000000), (2342021483/5000000000)⟩, ⟨(3058096833981/20000000000000), (269714220046729/500000000000000)⟩⟩,
   [⟨⟨(13/42), (87/280)⟩, [strip260Cell9, strip260Cell10]⟩]⟩

theorem strip260Box2_checked : strip260Box2.check 18 = true := by decide +kernel

def strip260Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip260Box0, strip260Box0_checked⟩,
   ⟨strip260Box1, strip260Box1_checked⟩,
   ⟨strip260Box2, strip260Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
