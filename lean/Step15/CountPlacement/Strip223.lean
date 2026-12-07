module

public import Step15.Cover.Strip223

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip223Cell0 : CountRectangle :=
  ⟨0, 3, ⟨(223/840), (166149195388489/625000000000000)⟩, ⟨(1/8), (3/16)⟩, strip223From0.certified 0 (by decide +kernel)⟩

def strip223Cell1 : CountRectangle :=
  ⟨1, 3, ⟨(223/840), (149/560)⟩, ⟨(3/16), (7/32)⟩, strip223From0.certified 1 (by decide +kernel)⟩

def strip223Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(223/840), (149/560)⟩, ⟨(-25/32), (-3/4)⟩, strip223From0.certified 2 (by decide +kernel)⟩

def strip223Cell3 : CountRectangle :=
  ⟨3, 3, ⟨(149/560), (4/15)⟩, ⟨(3/16), (7/32)⟩, strip223From0.certified 3 (by decide +kernel)⟩

def strip223Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(149/560), (4/15)⟩, ⟨(-25/32), (-3/4)⟩, strip223From0.certified 4 (by decide +kernel)⟩

def strip223Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(223/840), (4/15)⟩, ⟨(-3/4), (-1/2)⟩, strip223From0.certified 5 (by decide +kernel)⟩

def strip223Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(223/840), (4/15)⟩, ⟨(-1/2), (-3/8)⟩, strip223From0.certified 6 (by decide +kernel)⟩

def strip223Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(223/840), (4/15)⟩, ⟨(-3/8), (-5/16)⟩, strip223From0.certified 7 (by decide +kernel)⟩

def strip223Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(223/840), (4/15)⟩, ⟨(-13/16), (-3/4)⟩, strip223From0.certified 8 (by decide +kernel)⟩

def strip223Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(223/840), (4/15)⟩, ⟨(-3/4), (-1/2)⟩, strip223From0.certified 9 (by decide +kernel)⟩

def strip223Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(223/840), (4/15)⟩, ⟨(-1/2), (-1/4)⟩, strip223From0.certified 10 (by decide +kernel)⟩

def strip223Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(223/840), (666050962923853/2500000000000000)⟩, ⟨(-1/2), (-3/8)⟩, strip223From0.certified 11 (by decide +kernel)⟩

def strip223Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(223/840), (4/15)⟩, ⟨(-3/8), (-5/16)⟩, strip223From0.certified 12 (by decide +kernel)⟩

def strip223Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(223/840), (4/15)⟩, ⟨(-5/16), (-1/4)⟩, strip223From0.certified 13 (by decide +kernel)⟩

def strip223Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(223/840), (4/15)⟩, ⟨(-1/4), 0⟩, strip223From0.certified 14 (by decide +kernel)⟩

def strip223Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(223/840), (4/15)⟩, ⟨0, (1/8)⟩, strip223From0.certified 15 (by decide +kernel)⟩

def strip223Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(223/840), (149/560)⟩, ⟨(1/8), (3/16)⟩, strip223From16.certified 0 (by decide +kernel)⟩

def strip223Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(149/560), (4/15)⟩, ⟨(1/8), (3/16)⟩, strip223From16.certified 1 (by decide +kernel)⟩

def strip223Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(223/840), (133241947007893/500000000000000)⟩, ⟨(-1/2), (-3/8)⟩, strip223From16.certified 2 (by decide +kernel)⟩

def strip223Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(223/840), (149/560)⟩, ⟨(-3/8), (-5/16)⟩, strip223From16.certified 3 (by decide +kernel)⟩

def strip223Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(149/560), (4/15)⟩, ⟨(-3/8), (-5/16)⟩, strip223From16.certified 4 (by decide +kernel)⟩

def strip223Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(223/840), (893/3360)⟩, ⟨(-5/16), (-19/64)⟩, strip223From16.certified 5 (by decide +kernel)⟩

def strip223Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(223/840), (893/3360)⟩, ⟨(-19/64), (-9/32)⟩, strip223From16.certified 6 (by decide +kernel)⟩

def strip223Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(893/3360), (149/560)⟩, ⟨(-5/16), (-19/64)⟩, strip223From16.certified 7 (by decide +kernel)⟩

def strip223Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(893/3360), (149/560)⟩, ⟨(-19/64), (-9/32)⟩, strip223From16.certified 8 (by decide +kernel)⟩

def strip223Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(223/840), (149/560)⟩, ⟨(-9/32), (-1/4)⟩, strip223From16.certified 9 (by decide +kernel)⟩

def strip223Cell26 : CountRectangle :=
  ⟨26, 4, ⟨(149/560), (179/672)⟩, ⟨(-5/16), (-19/64)⟩, strip223From16.certified 10 (by decide +kernel)⟩

def strip223Cell27 : CountRectangle :=
  ⟨27, 4, ⟨(149/560), (179/672)⟩, ⟨(-19/64), (-9/32)⟩, strip223From16.certified 11 (by decide +kernel)⟩

def strip223Cell28 : CountRectangle :=
  ⟨28, 4, ⟨(179/672), (4/15)⟩, ⟨(-5/16), (-19/64)⟩, strip223From16.certified 12 (by decide +kernel)⟩

def strip223Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(179/672), (4/15)⟩, ⟨(-19/64), (-9/32)⟩, strip223From16.certified 13 (by decide +kernel)⟩

def strip223Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(149/560), (4/15)⟩, ⟨(-9/32), (-1/4)⟩, strip223From16.certified 14 (by decide +kernel)⟩

def strip223Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(223/840), (149/560)⟩, ⟨(-1/4), (-3/16)⟩, strip223From16.certified 15 (by decide +kernel)⟩

def strip223Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(149/560), (4/15)⟩, ⟨(-1/4), (-3/16)⟩, strip223From32.certified 0 (by decide +kernel)⟩

def strip223Cell33 : CountRectangle :=
  ⟨33, 4, ⟨(223/840), (4/15)⟩, ⟨(-3/16), (-1/8)⟩, strip223From32.certified 1 (by decide +kernel)⟩

def strip223Cell34 : CountRectangle :=
  ⟨34, 4, ⟨(223/840), (4/15)⟩, ⟨(-1/8), 0⟩, strip223From32.certified 2 (by decide +kernel)⟩

def strip223Cell35 : CountRectangle :=
  ⟨35, 4, ⟨(223/840), (4/15)⟩, ⟨0, (1/8)⟩, strip223From32.certified 3 (by decide +kernel)⟩

def strip223Cell36 : CountRectangle :=
  ⟨36, 4, ⟨(223/840), (149/560)⟩, ⟨(1/8), (3/16)⟩, strip223From32.certified 4 (by decide +kernel)⟩

def strip223Cell37 : CountRectangle :=
  ⟨37, 4, ⟨(149/560), (4/15)⟩, ⟨(1/8), (3/16)⟩, strip223From32.certified 5 (by decide +kernel)⟩

def strip223Cell38 : CountRectangle :=
  ⟨38, 4, ⟨(223/840), (149/560)⟩, ⟨(1/8), (3/16)⟩, strip223From32.certified 6 (by decide +kernel)⟩

def strip223Cell39 : CountRectangle :=
  ⟨39, 4, ⟨(149/560), (4/15)⟩, ⟨(1/8), (3/16)⟩, strip223From32.certified 7 (by decide +kernel)⟩

def strip223Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(223/840), (149/560)⟩, ⟨(-13/16), (-3/4)⟩, strip223From32.certified 8 (by decide +kernel)⟩

def strip223Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(149/560), (4/15)⟩, ⟨(-13/16), (-3/4)⟩, strip223From32.certified 9 (by decide +kernel)⟩

def strip223Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(223/840), (4/15)⟩, ⟨(-3/4), (-1/2)⟩, strip223From32.certified 10 (by decide +kernel)⟩

def strip223Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(223/840), (4/15)⟩, ⟨(-1/2), 0⟩, strip223From32.certified 11 (by decide +kernel)⟩

def strip223Cell44 : CountRectangle :=
  ⟨44, 4, ⟨(223/840), (149/560)⟩, ⟨(1/8), (3/16)⟩, strip223From32.certified 12 (by decide +kernel)⟩

def strip223Cell45 : CountRectangle :=
  ⟨45, 4, ⟨(149/560), (4/15)⟩, ⟨(1/8), (3/16)⟩, strip223From32.certified 13 (by decide +kernel)⟩

def strip223Cell46 : CountRectangle :=
  ⟨46, 4, ⟨(223/840), (149/560)⟩, ⟨(3/16), (7/32)⟩, strip223From32.certified 14 (by decide +kernel)⟩

def strip223Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(223/840), (149/560)⟩, ⟨(-25/32), (-3/4)⟩, strip223From32.certified 15 (by decide +kernel)⟩

def strip223Cell48 : CountRectangle :=
  ⟨48, 4, ⟨(149/560), (179/672)⟩, ⟨(3/16), (7/32)⟩, strip223From48.certified 0 (by decide +kernel)⟩

def strip223Cell49 : CountRectangle :=
  ⟨49, 4, ⟨(179/672), (4/15)⟩, ⟨(3/16), (7/32)⟩, strip223From48.certified 1 (by decide +kernel)⟩

def strip223Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(149/560), (4/15)⟩, ⟨(-25/32), (-3/4)⟩, strip223From48.certified 2 (by decide +kernel)⟩

def strip223Cell51 : CountRectangle :=
  ⟨51, 5, ⟨(223/840), (4/15)⟩, ⟨(-3/4), (-1/2)⟩, strip223From48.certified 3 (by decide +kernel)⟩

def strip223Cell52 : CountRectangle :=
  ⟨52, 5, ⟨(223/840), (4/15)⟩, ⟨(-1/2), 0⟩, strip223From48.certified 4 (by decide +kernel)⟩

def strip223Box0 : CountCover :=
  ⟨⟨⟨(223/840), (4/15)⟩, ⟨(-21753/12500), (-80761/100000)⟩, (11863/50000), (85707/100000), (59067/100000), (87811/100000), (11863/50000), (464/3125), (10890136358439210406166647145409079502669345201/8119586931981260233211615352582011816625000000), ⟨(2207932193/5000000000), (4597530739/10000000000)⟩, ⟨(-100010086165467/125000000000000), (-178314811838873/500000000000000)⟩⟩,
   [⟨⟨(223/840), (166149195388489/625000000000000)⟩, [strip223Cell0, strip223Cell1, strip223Cell2, strip223Cell5, strip223Cell6, strip223Cell7]⟩,
    ⟨⟨(166149195388489/625000000000000), (149/560)⟩, [strip223Cell1, strip223Cell2, strip223Cell5, strip223Cell6, strip223Cell7]⟩,
    ⟨⟨(149/560), (4/15)⟩, [strip223Cell3, strip223Cell4, strip223Cell5, strip223Cell6, strip223Cell7]⟩]⟩

theorem strip223Box0_checked : strip223Box0.check 15 = true := by decide +kernel

def strip223Box1 : CountCover :=
  ⟨⟨⟨(223/840), (4/15)⟩, ⟨(-86241/50000), (-80761/100000)⟩, (21631/100000), (87299/100000), (1656/3125), (16081/20000), (21631/100000), (12661/100000), (106081970661238579934191522349159431111776491018130775183/79208554066780637881555388076424974365870394686281250000), ⟨(2207932193/5000000000), (4582316251/10000000000)⟩, ⟨(-395183535802491/500000000000000), (-178314811838873/500000000000000)⟩⟩,
   [⟨⟨(223/840), (4/15)⟩, [strip223Cell8, strip223Cell9, strip223Cell10]⟩]⟩

theorem strip223Box1_checked : strip223Box1.check 15 = true := by decide +kernel

def strip223Box2 : CountCover :=
  ⟨⟨⟨(223/840), (4/15)⟩, ⟨(-40381/50000), (7551/20000)⟩, (11863/50000), (85707/100000), (28969/50000), (42191/50000), (11863/50000), (3689/25000), (10890136358439210406166647145409079502669345201/8119586931981260233211615352582011816625000000), ⟨(2207932193/5000000000), (4597530739/10000000000)⟩, ⟨(-185652888771559/500000000000000), (34715954610189/200000000000000)⟩⟩,
   [⟨⟨(223/840), (149/560)⟩, [strip223Cell11, strip223Cell12, strip223Cell13, strip223Cell14, strip223Cell15, strip223Cell16]⟩,
    ⟨⟨(149/560), (666050962923853/2500000000000000)⟩, [strip223Cell11, strip223Cell12, strip223Cell13, strip223Cell14, strip223Cell15, strip223Cell17]⟩,
    ⟨⟨(666050962923853/2500000000000000), (4/15)⟩, [strip223Cell12, strip223Cell13, strip223Cell14, strip223Cell15, strip223Cell17]⟩]⟩

theorem strip223Box2_checked : strip223Box2.check 15 = true := by decide +kernel

def strip223Box3 : CountCover :=
  ⟨⟨⟨(223/840), (4/15)⟩, ⟨(-40381/50000), (7551/20000)⟩, (5071/20000), (84751/100000), (53911/100000), (78631/100000), (5071/20000), (3761/25000), (980957135960180116043313912845123295900055296797/736028833364422883651524317889116070009500000000), ⟨(2207932193/5000000000), (921865259/2000000000)⟩, ⟨(-37225841023679/100000000000000), (6961004570709/40000000000000)⟩⟩,
   [⟨⟨(223/840), (893/3360)⟩, [strip223Cell18, strip223Cell19, strip223Cell21, strip223Cell22, strip223Cell25, strip223Cell31, strip223Cell33, strip223Cell34, strip223Cell35, strip223Cell36]⟩,
    ⟨⟨(893/3360), (149/560)⟩, [strip223Cell18, strip223Cell19, strip223Cell23, strip223Cell24, strip223Cell25, strip223Cell31, strip223Cell33, strip223Cell34, strip223Cell35, strip223Cell36]⟩,
    ⟨⟨(149/560), (179/672)⟩, [strip223Cell18, strip223Cell20, strip223Cell26, strip223Cell27, strip223Cell30, strip223Cell32, strip223Cell33, strip223Cell34, strip223Cell35, strip223Cell37]⟩,
    ⟨⟨(179/672), (133241947007893/500000000000000)⟩, [strip223Cell18, strip223Cell20, strip223Cell28, strip223Cell29, strip223Cell30, strip223Cell32, strip223Cell33, strip223Cell34, strip223Cell35, strip223Cell37]⟩,
    ⟨⟨(133241947007893/500000000000000), (4/15)⟩, [strip223Cell20, strip223Cell28, strip223Cell29, strip223Cell30, strip223Cell32, strip223Cell33, strip223Cell34, strip223Cell35, strip223Cell37]⟩]⟩

theorem strip223Box3_checked : strip223Box3.check 15 = true := by decide +kernel

def strip223Box4 : CountCover :=
  ⟨⟨⟨(223/840), (4/15)⟩, ⟨(18877/50000), (15627/10000)⟩, (11863/50000), (85707/100000), (58809/100000), (21791/25000), (11863/50000), (1853/12500), (10890136358439210406166647145409079502669345201/8119586931981260233211615352582011816625000000), ⟨(2207932193/5000000000), (4597530739/10000000000)⟩, ⟨(41679136007261/250000000000000), (71845612858353/100000000000000)⟩⟩,
   [⟨⟨(223/840), (149/560)⟩, [strip223Cell38, strip223Cell40, strip223Cell42, strip223Cell43]⟩,
    ⟨⟨(149/560), (4/15)⟩, [strip223Cell39, strip223Cell41, strip223Cell42, strip223Cell43]⟩]⟩

theorem strip223Box4_checked : strip223Box4.check 15 = true := by decide +kernel

def strip223Box5 : CountCover :=
  ⟨⟨⟨(223/840), (4/15)⟩, ⟨(18877/50000), (15627/10000)⟩, (24629/100000), (85259/100000), (54287/100000), (80783/100000), (24629/100000), (14631/100000), (61540988251241720514924392528114672220861820261/46131409626667354882036870575388958513343750000), ⟨(2207932193/5000000000), (1151018269/2500000000)⟩, ⟨(41679136007261/250000000000000), (17986962489663/25000000000000)⟩⟩,
   [⟨⟨(223/840), (149/560)⟩, [strip223Cell44, strip223Cell46, strip223Cell47, strip223Cell51, strip223Cell52]⟩,
    ⟨⟨(149/560), (179/672)⟩, [strip223Cell45, strip223Cell48, strip223Cell50, strip223Cell51, strip223Cell52]⟩,
    ⟨⟨(179/672), (4/15)⟩, [strip223Cell45, strip223Cell49, strip223Cell50, strip223Cell51, strip223Cell52]⟩]⟩

theorem strip223Box5_checked : strip223Box5.check 15 = true := by decide +kernel

def strip223Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip223Box0, strip223Box0_checked⟩,
   ⟨strip223Box1, strip223Box1_checked⟩,
   ⟨strip223Box2, strip223Box2_checked⟩,
   ⟨strip223Box3, strip223Box3_checked⟩,
   ⟨strip223Box4, strip223Box4_checked⟩,
   ⟨strip223Box5, strip223Box5_checked⟩]

end Sharp.Step15.CountPlacement
