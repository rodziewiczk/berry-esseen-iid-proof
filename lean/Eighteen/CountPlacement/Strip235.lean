module

public import Eighteen.Cover.Strip235

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip235Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(47/168), (2522226087728177/9000000000000000)⟩, ⟨(1/8), (3/16)⟩, strip235From0.certified 0 (by decide +kernel)⟩

def strip235Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(47/168), (941/3360)⟩, ⟨(3/16), (7/32)⟩, strip235From0.certified 1 (by decide +kernel)⟩

def strip235Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(941/3360), (157/560)⟩, ⟨(3/16), (7/32)⟩, strip235From0.certified 2 (by decide +kernel)⟩

def strip235Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(47/168), (941/3360)⟩, ⟨(-25/32), (-3/4)⟩, strip235From0.certified 3 (by decide +kernel)⟩

def strip235Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(941/3360), (157/560)⟩, ⟨(-25/32), (-3/4)⟩, strip235From0.certified 4 (by decide +kernel)⟩

def strip235Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(157/560), (943/3360)⟩, ⟨(3/16), (7/32)⟩, strip235From0.certified 5 (by decide +kernel)⟩

def strip235Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(943/3360), (59/210)⟩, ⟨(3/16), (7/32)⟩, strip235From0.certified 6 (by decide +kernel)⟩

def strip235Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(157/560), (943/3360)⟩, ⟨(-25/32), (-3/4)⟩, strip235From0.certified 7 (by decide +kernel)⟩

def strip235Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(943/3360), (59/210)⟩, ⟨(-25/32), (-3/4)⟩, strip235From0.certified 8 (by decide +kernel)⟩

def strip235Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(47/168), (157/560)⟩, ⟨(-3/4), (-11/16)⟩, strip235From0.certified 9 (by decide +kernel)⟩

def strip235Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(157/560), (59/210)⟩, ⟨(-3/4), (-11/16)⟩, strip235From0.certified 10 (by decide +kernel)⟩

def strip235Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(47/168), (59/210)⟩, ⟨(-11/16), (-5/8)⟩, strip235From0.certified 11 (by decide +kernel)⟩

def strip235Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(47/168), (59/210)⟩, ⟨(-5/8), (-1/2)⟩, strip235From0.certified 12 (by decide +kernel)⟩

def strip235Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(47/168), (59/210)⟩, ⟨(-1/2), (-3/8)⟩, strip235From0.certified 13 (by decide +kernel)⟩

def strip235Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(47/168), (157/560)⟩, ⟨(-3/8), (-5/16)⟩, strip235From0.certified 14 (by decide +kernel)⟩

def strip235Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(157/560), (59/210)⟩, ⟨(-3/8), (-5/16)⟩, strip235From0.certified 15 (by decide +kernel)⟩

def strip235Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(47/168), (59/210)⟩, ⟨(-5/16), (-1/4)⟩, strip235From16.certified 0 (by decide +kernel)⟩

def strip235Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(47/168), (59/210)⟩, ⟨(-1/2), 0⟩, strip235From16.certified 1 (by decide +kernel)⟩

def strip235Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(47/168), (59/210)⟩, ⟨0, (1/4)⟩, strip235From16.certified 2 (by decide +kernel)⟩

def strip235Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(47/168), (59/210)⟩, ⟨0, (1/4)⟩, strip235From16.certified 3 (by decide +kernel)⟩

def strip235Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(47/168), (59/210)⟩, ⟨(1/4), (1/2)⟩, strip235From16.certified 4 (by decide +kernel)⟩

def strip235Cell21 : CountRectangle :=
  ⟨21, 6, ⟨(47/168), (59/210)⟩, ⟨(-1/2), 0⟩, strip235From16.certified 5 (by decide +kernel)⟩

def strip235Box0 : CountCover :=
  ⟨⟨⟨(47/168), (59/210)⟩, ⟨(-184683/100000), (-38143/50000)⟩, (23921/100000), (88119/100000), (51537/100000), (38781/50000), (23921/100000), (14673/100000), (618520729067653085230992763909584278883964458931525895254951/475836535063563104511909403913442155297698937263068750000000), ⟨(561102683/1250000000), (2320062419/5000000000)⟩, ⟨(-428476087728177/500000000000000), (-21402139637669/62500000000000)⟩⟩,
   [⟨⟨(47/168), (941/3360)⟩, [strip235Cell0, strip235Cell1, strip235Cell3, strip235Cell9, strip235Cell11, strip235Cell12, strip235Cell13, strip235Cell14, strip235Cell16]⟩,
    ⟨⟨(941/3360), (2522226087728177/9000000000000000)⟩, [strip235Cell0, strip235Cell2, strip235Cell4, strip235Cell9, strip235Cell11, strip235Cell12, strip235Cell13, strip235Cell14, strip235Cell16]⟩,
    ⟨⟨(2522226087728177/9000000000000000), (157/560)⟩, [strip235Cell2, strip235Cell4, strip235Cell9, strip235Cell11, strip235Cell12, strip235Cell13, strip235Cell14, strip235Cell16]⟩,
    ⟨⟨(157/560), (943/3360)⟩, [strip235Cell5, strip235Cell7, strip235Cell10, strip235Cell11, strip235Cell12, strip235Cell13, strip235Cell15, strip235Cell16]⟩,
    ⟨⟨(943/3360), (59/210)⟩, [strip235Cell6, strip235Cell8, strip235Cell10, strip235Cell11, strip235Cell12, strip235Cell13, strip235Cell15, strip235Cell16]⟩]⟩

theorem strip235Box0_checked : strip235Box0.check 18 = true := by decide +kernel

def strip235Box1 : CountCover :=
  ⟨⟨⟨(47/168), (59/210)⟩, ⟨(-76287/100000), (32111/100000)⟩, (2207/12500), (18249/20000), (11263/25000), (7019/10000), (2207/12500), (10997/100000), (4219733920137937091998340105169750184997570193000165757836959/3219353562123046507548589418325369407939293043188525000000000), ⟨(561102683/1250000000), (4602467051/10000000000)⟩, ⟨(-351108403919637/1000000000000000), (147789819474661/1000000000000000)⟩⟩,
   [⟨⟨(47/168), (59/210)⟩, [strip235Cell17, strip235Cell18]⟩]⟩

theorem strip235Box1_checked : strip235Box1.check 18 = true := by decide +kernel

def strip235Box2 : CountCover :=
  ⟨⟨⟨(47/168), (59/210)⟩, ⟨(3211/10000), (140507/100000)⟩, (15897/100000), (23067/25000), (46359/100000), (35833/50000), (15897/100000), (9861/100000), (38176610735132481856939462310678564505421035667021429/29182003682561062762607533154879569504234775000000000), ⟨(561102683/1250000000), (4591838491/10000000000)⟩, ⟨(1801700715113/12500000000000), (645185450854937/1000000000000000)⟩⟩,
   [⟨⟨(47/168), (59/210)⟩, [strip235Cell19, strip235Cell20, strip235Cell21]⟩]⟩

theorem strip235Box2_checked : strip235Box2.check 18 = true := by decide +kernel

def strip235Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip235Box0, strip235Box0_checked⟩,
   ⟨strip235Box1, strip235Box1_checked⟩,
   ⟨strip235Box2, strip235Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
