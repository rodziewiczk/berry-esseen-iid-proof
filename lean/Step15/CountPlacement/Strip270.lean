module

public import Step15.Cover.Strip270

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip270Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(9/28), (271/840)⟩, ⟨0, (1/8)⟩, strip270From0.certified 0 (by decide +kernel)⟩

def strip270Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(9/28), (541/1680)⟩, ⟨(1/8), (3/16)⟩, strip270From0.certified 1 (by decide +kernel)⟩

def strip270Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(541/1680), (271/840)⟩, ⟨(1/8), (3/16)⟩, strip270From0.certified 2 (by decide +kernel)⟩

def strip270Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(9/28), (271/840)⟩, ⟨(-13/16), (-3/4)⟩, strip270From0.certified 3 (by decide +kernel)⟩

def strip270Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(9/28), (271/840)⟩, ⟨(-3/4), (-1/2)⟩, strip270From0.certified 4 (by decide +kernel)⟩

def strip270Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(9/28), (271/840)⟩, ⟨0, (1/8)⟩, strip270From0.certified 5 (by decide +kernel)⟩

def strip270Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(9/28), (541/1680)⟩, ⟨(1/8), (3/16)⟩, strip270From0.certified 6 (by decide +kernel)⟩

def strip270Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(541/1680), (271/840)⟩, ⟨(1/8), (3/16)⟩, strip270From0.certified 7 (by decide +kernel)⟩

def strip270Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(9/28), (271/840)⟩, ⟨(-13/16), (-3/4)⟩, strip270From0.certified 8 (by decide +kernel)⟩

def strip270Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(9/28), (271/840)⟩, ⟨(-3/4), (-1/2)⟩, strip270From0.certified 9 (by decide +kernel)⟩

def strip270Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(9/28), (271/840)⟩, ⟨(-5/8), (-1/2)⟩, strip270From0.certified 10 (by decide +kernel)⟩

def strip270Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(9/28), (271/840)⟩, ⟨(-1/2), (-3/8)⟩, strip270From0.certified 11 (by decide +kernel)⟩

def strip270Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(9/28), (271/840)⟩, ⟨(-3/8), (-5/16)⟩, strip270From0.certified 12 (by decide +kernel)⟩

def strip270Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(9/28), (271/840)⟩, ⟨(-5/16), (-1/4)⟩, strip270From0.certified 13 (by decide +kernel)⟩

def strip270Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(9/28), (271/840)⟩, ⟨(-1/4), 0⟩, strip270From0.certified 14 (by decide +kernel)⟩

def strip270Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(9/28), (271/840)⟩, ⟨0, (1/8)⟩, strip270From0.certified 15 (by decide +kernel)⟩

def strip270Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(9/28), (271/840)⟩, ⟨0, (1/4)⟩, strip270From16.certified 0 (by decide +kernel)⟩

def strip270Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(9/28), (271/840)⟩, ⟨(1/4), (1/2)⟩, strip270From16.certified 1 (by decide +kernel)⟩

def strip270Box0 : CountCover :=
  ⟨⟨⟨(9/28), (271/840)⟩, ⟨(-40357/25000), (-77343/100000)⟩, (3951/25000), (2806/3125), (4463/10000), (17171/25000), (3951/25000), (3019/25000), (2023022176727/1680000000000), ⟨(1167562217/2500000000), (1196536663/2500000000)⟩, ⟨(-48288630108691/62500000000000), (-90302764549431/250000000000000)⟩⟩,
   [⟨⟨(9/28), (541/1680)⟩, [strip270Cell0, strip270Cell1, strip270Cell3, strip270Cell4]⟩,
    ⟨⟨(541/1680), (271/840)⟩, [strip270Cell0, strip270Cell2, strip270Cell3, strip270Cell4]⟩]⟩

theorem strip270Box0_checked : strip270Box0.check 15 = true := by decide +kernel

def strip270Box1 : CountCover :=
  ⟨⟨⟨(9/28), (271/840)⟩, ⟨(-162137/100000), (-77343/100000)⟩, (4353/25000), (11099/12500), (45871/100000), (69921/100000), (4353/25000), (513/4000), (143993457987946125105850078954345483346471461341665729583479887/119686655952562521473658408192457997540474896443417080000000000), ⟨(1167562217/2500000000), (4797332569/10000000000)⟩, ⟨(-777825110739953/1000000000000000), (-90302764549431/250000000000000)⟩⟩,
   [⟨⟨(9/28), (541/1680)⟩, [strip270Cell5, strip270Cell6, strip270Cell8, strip270Cell9]⟩,
    ⟨⟨(541/1680), (271/840)⟩, [strip270Cell5, strip270Cell7, strip270Cell8, strip270Cell9]⟩]⟩

theorem strip270Box1_checked : strip270Box1.check 15 = true := by decide +kernel

def strip270Box2 : CountCover :=
  ⟨⟨⟨(9/28), (271/840)⟩, ⟨(-2417/3125), (40033/100000)⟩, (11131/50000), (85609/100000), (24977/50000), (1849/2500), (11131/50000), (16519/100000), (5673023093574028908289160914947436349129232861764650665491334032326909/4722223388936372415570423552423218312131654173594119770914310000000000), ⟨(1167562217/2500000000), (2415457157/5000000000)⟩, ⟨(-5838159948469/15625000000000), (96697996366181/500000000000000)⟩⟩,
   [⟨⟨(9/28), (271/840)⟩, [strip270Cell10, strip270Cell11, strip270Cell12, strip270Cell13, strip270Cell14, strip270Cell15]⟩]⟩

theorem strip270Box2_checked : strip270Box2.check 15 = true := by decide +kernel

def strip270Box3 : CountCover :=
  ⟨⟨⟨(9/28), (271/840)⟩, ⟨(1251/3125), (137273/100000)⟩, (15331/100000), (90161/100000), (1367/3125), (1687/2500), (15331/100000), (5659/50000), (2023022176727/1680000000000), ⟨(1167562217/2500000000), (597856411/1250000000)⟩, ⟨(1460620333467/7812500000000), (82069543107203/125000000000000)⟩⟩,
   [⟨⟨(9/28), (271/840)⟩, [strip270Cell16, strip270Cell17]⟩]⟩

theorem strip270Box3_checked : strip270Box3.check 15 = true := by decide +kernel

def strip270Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip270Box0, strip270Box0_checked⟩,
   ⟨strip270Box1, strip270Box1_checked⟩,
   ⟨strip270Box2, strip270Box2_checked⟩,
   ⟨strip270Box3, strip270Box3_checked⟩]

end Sharp.Step15.CountPlacement
