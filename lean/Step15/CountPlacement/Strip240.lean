module

public import Step15.Cover.Strip240

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip240Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(2/7), (537643778188519/1875000000000000)⟩, ⟨(-3/4), (-1/2)⟩, strip240From0.certified 0 (by decide +kernel)⟩

def strip240Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(2/7), (241/840)⟩, ⟨(-1/2), (-3/8)⟩, strip240From0.certified 1 (by decide +kernel)⟩

def strip240Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(2/7), (241/840)⟩, ⟨(-3/8), (-1/4)⟩, strip240From0.certified 2 (by decide +kernel)⟩

def strip240Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(2/7), (241/840)⟩, ⟨(-1/4), 0⟩, strip240From0.certified 3 (by decide +kernel)⟩

def strip240Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(2/7), (241/840)⟩, ⟨(-1/2), 0⟩, strip240From0.certified 4 (by decide +kernel)⟩

def strip240Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(2/7), (241/840)⟩, ⟨(-1/2), 0⟩, strip240From0.certified 5 (by decide +kernel)⟩

def strip240Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(2/7), (241/840)⟩, ⟨0, (1/4)⟩, strip240From0.certified 6 (by decide +kernel)⟩

def strip240Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(2/7), (241/840)⟩, ⟨(1/4), (1/2)⟩, strip240From0.certified 7 (by decide +kernel)⟩

def strip240Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(2/7), (241/840)⟩, ⟨(-1/2), 0⟩, strip240From0.certified 8 (by decide +kernel)⟩

def strip240Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(2/7), (241/840)⟩, ⟨0, (1/8)⟩, strip240From0.certified 9 (by decide +kernel)⟩

def strip240Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(2/7), (241/840)⟩, ⟨(1/8), (3/16)⟩, strip240From0.certified 10 (by decide +kernel)⟩

def strip240Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(2/7), (241/840)⟩, ⟨(-13/16), (-3/4)⟩, strip240From0.certified 11 (by decide +kernel)⟩

def strip240Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(2/7), (241/840)⟩, ⟨(-3/4), (-1/2)⟩, strip240From0.certified 12 (by decide +kernel)⟩

def strip240Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(2/7), (241/840)⟩, ⟨(-1/4), 0⟩, strip240From0.certified 13 (by decide +kernel)⟩

def strip240Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(2/7), (241/840)⟩, ⟨0, (1/8)⟩, strip240From0.certified 14 (by decide +kernel)⟩

def strip240Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(2/7), (481/1680)⟩, ⟨(1/8), (3/16)⟩, strip240From0.certified 15 (by decide +kernel)⟩

def strip240Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(481/1680), (241/840)⟩, ⟨(1/8), (3/16)⟩, strip240From16.certified 0 (by decide +kernel)⟩

def strip240Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(2/7), (1921/6720)⟩, ⟨(3/16), (13/64)⟩, strip240From16.certified 1 (by decide +kernel)⟩

def strip240Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(1921/6720), (961/3360)⟩, ⟨(3/16), (13/64)⟩, strip240From16.certified 2 (by decide +kernel)⟩

def strip240Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(2/7), (961/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip240From16.certified 3 (by decide +kernel)⟩

def strip240Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(961/3360), (641/2240)⟩, ⟨(3/16), (13/64)⟩, strip240From16.certified 4 (by decide +kernel)⟩

def strip240Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(641/2240), (481/1680)⟩, ⟨(3/16), (13/64)⟩, strip240From16.certified 5 (by decide +kernel)⟩

def strip240Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(961/3360), (481/1680)⟩, ⟨(-51/64), (-25/32)⟩, strip240From16.certified 6 (by decide +kernel)⟩

def strip240Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(2/7), (481/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip240From16.certified 7 (by decide +kernel)⟩

def strip240Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(481/1680), (1283/4480)⟩, ⟨(3/16), (13/64)⟩, strip240From16.certified 8 (by decide +kernel)⟩

def strip240Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(1283/4480), (55/192)⟩, ⟨(3/16), (13/64)⟩, strip240From16.certified 9 (by decide +kernel)⟩

def strip240Cell26 : CountRectangle :=
  ⟨26, 4, ⟨(55/192), (3851/13440)⟩, ⟨(3/16), (13/64)⟩, strip240From16.certified 10 (by decide +kernel)⟩

def strip240Cell27 : CountRectangle :=
  ⟨27, 4, ⟨(3851/13440), (321/1120)⟩, ⟨(3/16), (13/64)⟩, strip240From16.certified 11 (by decide +kernel)⟩

def strip240Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(481/1680), (321/1120)⟩, ⟨(-51/64), (-25/32)⟩, strip240From16.certified 12 (by decide +kernel)⟩

def strip240Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(321/1120), (3853/13440)⟩, ⟨(3/16), (13/64)⟩, strip240From16.certified 13 (by decide +kernel)⟩

def strip240Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(3853/13440), (1927/6720)⟩, ⟨(3/16), (13/64)⟩, strip240From16.certified 14 (by decide +kernel)⟩

def strip240Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(1927/6720), (257/896)⟩, ⟨(3/16), (13/64)⟩, strip240From16.certified 15 (by decide +kernel)⟩

def strip240Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(257/896), (241/840)⟩, ⟨(3/16), (13/64)⟩, strip240From32.certified 0 (by decide +kernel)⟩

def strip240Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(321/1120), (241/840)⟩, ⟨(-51/64), (-25/32)⟩, strip240From32.certified 1 (by decide +kernel)⟩

def strip240Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(481/1680), (241/840)⟩, ⟨(-25/32), (-3/4)⟩, strip240From32.certified 2 (by decide +kernel)⟩

def strip240Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(2/7), (241/840)⟩, ⟨(-3/4), (-1/2)⟩, strip240From32.certified 3 (by decide +kernel)⟩

def strip240Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(2/7), (481/1680)⟩, ⟨(-9/16), (-1/2)⟩, strip240From32.certified 4 (by decide +kernel)⟩

def strip240Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(481/1680), (2147432693283313/7500000000000000)⟩, ⟨(-9/16), (-17/32)⟩, strip240From32.certified 5 (by decide +kernel)⟩

def strip240Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(481/1680), (241/840)⟩, ⟨(-17/32), (-1/2)⟩, strip240From32.certified 6 (by decide +kernel)⟩

def strip240Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(2/7), (481/1680)⟩, ⟨(-1/2), (-7/16)⟩, strip240From32.certified 7 (by decide +kernel)⟩

def strip240Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(481/1680), (241/840)⟩, ⟨(-1/2), (-7/16)⟩, strip240From32.certified 8 (by decide +kernel)⟩

def strip240Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(2/7), (241/840)⟩, ⟨(-7/16), (-3/8)⟩, strip240From32.certified 9 (by decide +kernel)⟩

def strip240Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(2/7), (481/1680)⟩, ⟨(-3/8), (-5/16)⟩, strip240From32.certified 10 (by decide +kernel)⟩

def strip240Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(481/1680), (241/840)⟩, ⟨(-3/8), (-5/16)⟩, strip240From32.certified 11 (by decide +kernel)⟩

def strip240Cell44 : CountRectangle :=
  ⟨44, 5, ⟨(2/7), (481/1680)⟩, ⟨(-5/16), (-1/4)⟩, strip240From32.certified 12 (by decide +kernel)⟩

def strip240Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(481/1680), (241/840)⟩, ⟨(-5/16), (-1/4)⟩, strip240From32.certified 13 (by decide +kernel)⟩

def strip240Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(2/7), (481/1680)⟩, ⟨(-1/4), (-3/16)⟩, strip240From32.certified 14 (by decide +kernel)⟩

def strip240Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(481/1680), (241/840)⟩, ⟨(-1/4), (-7/32)⟩, strip240From32.certified 15 (by decide +kernel)⟩

def strip240Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(481/1680), (241/840)⟩, ⟨(-7/32), (-3/16)⟩, strip240From48.certified 0 (by decide +kernel)⟩

def strip240Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(2/7), (481/1680)⟩, ⟨(-3/16), (-5/32)⟩, strip240From48.certified 1 (by decide +kernel)⟩

def strip240Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(2/7), (961/3360)⟩, ⟨(-5/32), (-1/8)⟩, strip240From48.certified 2 (by decide +kernel)⟩

def strip240Cell51 : CountRectangle :=
  ⟨51, 5, ⟨(961/3360), (481/1680)⟩, ⟨(-5/32), (-1/8)⟩, strip240From48.certified 3 (by decide +kernel)⟩

def strip240Cell52 : CountRectangle :=
  ⟨52, 5, ⟨(481/1680), (321/1120)⟩, ⟨(-3/16), (-5/32)⟩, strip240From48.certified 4 (by decide +kernel)⟩

def strip240Cell53 : CountRectangle :=
  ⟨53, 5, ⟨(321/1120), (241/840)⟩, ⟨(-3/16), (-5/32)⟩, strip240From48.certified 5 (by decide +kernel)⟩

def strip240Cell54 : CountRectangle :=
  ⟨54, 5, ⟨(481/1680), (321/1120)⟩, ⟨(-5/32), (-1/8)⟩, strip240From48.certified 6 (by decide +kernel)⟩

def strip240Cell55 : CountRectangle :=
  ⟨55, 5, ⟨(321/1120), (241/840)⟩, ⟨(-5/32), (-1/8)⟩, strip240From48.certified 7 (by decide +kernel)⟩

def strip240Cell56 : CountRectangle :=
  ⟨56, 5, ⟨(2/7), (241/840)⟩, ⟨(-1/8), (-1/16)⟩, strip240From48.certified 8 (by decide +kernel)⟩

def strip240Cell57 : CountRectangle :=
  ⟨57, 5, ⟨(2/7), (241/840)⟩, ⟨(-1/16), 0⟩, strip240From48.certified 9 (by decide +kernel)⟩

def strip240Cell58 : CountRectangle :=
  ⟨58, 5, ⟨(2/7), (241/840)⟩, ⟨0, (1/2)⟩, strip240From48.certified 10 (by decide +kernel)⟩

def strip240Box0 : CountCover :=
  ⟨⟨⟨(2/7), (241/840)⟩, ⟨(-21411/12500), (-15931/20000)⟩, (21259/100000), (43459/50000), (13519/25000), (81921/100000), (21259/100000), (3607/25000), (24373365527971482905334143046857234357600088171115401533797/18901540642111189053148346075883062011014608911560937500000), ⟨(2258769757/5000000000), (4677211629/10000000000)⟩, ⟨(-100143778188519/125000000000000), (-35984460998767/100000000000000)⟩⟩,
   [⟨⟨(2/7), (537643778188519/1875000000000000)⟩, [strip240Cell0, strip240Cell1, strip240Cell2, strip240Cell3]⟩,
    ⟨⟨(537643778188519/1875000000000000), (241/840)⟩, [strip240Cell1, strip240Cell2, strip240Cell3]⟩]⟩

theorem strip240Box0_checked : strip240Box0.check 15 = true := by decide +kernel

def strip240Box1 : CountCover :=
  ⟨⟨⟨(2/7), (241/840)⟩, ⟨(-166871/100000), (-15931/20000)⟩, (19431/100000), (88243/100000), (24733/50000), (15221/20000), (19431/100000), (31/250), (502427193039401483411145260939028744224671538177677535025119/390661818705711733171283955435839059519546816164918750000000), ⟨(2258769757/5000000000), (466416573/1000000000)⟩, ⟨(-77831399953083/100000000000000), (-35984460998767/100000000000000)⟩⟩,
   [⟨⟨(2/7), (241/840)⟩, [strip240Cell4]⟩]⟩

theorem strip240Box1_checked : strip240Box1.check 15 = true := by decide +kernel

def strip240Box2 : CountCover :=
  ⟨⟨⟨(2/7), (241/840)⟩, ⟨(-9957/12500), (9623/25000)⟩, (16429/100000), (89981/100000), (1121/2500), (34899/50000), (16429/100000), (5369/50000), (6838092419165262315254657801164398822271641339821232758603/5285401324422857734118324566659830236902916946681250000000), ⟨(2258769757/5000000000), (4642661803/10000000000)⟩, ⟨(-46226983572471/125000000000000), (44676334530269/250000000000000)⟩⟩,
   [⟨⟨(2/7), (241/840)⟩, [strip240Cell5, strip240Cell6, strip240Cell7]⟩]⟩

theorem strip240Box2_checked : strip240Box2.check 15 = true := by decide +kernel

def strip240Box3 : CountCover :=
  ⟨⟨⟨(2/7), (241/840)⟩, ⟨(-9957/12500), (9623/25000)⟩, (9203/50000), (44401/50000), (12061/25000), (72717/100000), (9203/50000), (11973/100000), (212970203549809341236487317604119665917184354347788857173019/165003848475860639129543630336446131732562983878043750000000), ⟨(2258769757/5000000000), (2328417307/5000000000)⟩, ⟨(-23184051125799/62500000000000), (22406359745261/125000000000000)⟩⟩,
   [⟨⟨(2/7), (241/840)⟩, [strip240Cell8, strip240Cell9, strip240Cell10, strip240Cell11, strip240Cell12]⟩]⟩

theorem strip240Box3_checked : strip240Box3.check 15 = true := by decide +kernel

def strip240Box4 : CountCover :=
  ⟨⟨⟨(2/7), (241/840)⟩, ⟨(-9957/12500), (9623/25000)⟩, (21529/100000), (87173/100000), (43277/100000), (18643/25000), (21529/100000), (681/5000), (30469270999107421775698906692452505151964962450311645300047892203679/23733565821876481936654327604279357799692678079478086105418750000000), ⟨(2258769757/5000000000), (4679135457/10000000000)⟩, ⟨(-46590151745349/125000000000000), (45027320502711/250000000000000)⟩⟩,
   [⟨⟨(2/7), (1921/6720)⟩, [strip240Cell13, strip240Cell14, strip240Cell15, strip240Cell17, strip240Cell19, strip240Cell23, strip240Cell35]⟩,
    ⟨⟨(1921/6720), (961/3360)⟩, [strip240Cell13, strip240Cell14, strip240Cell15, strip240Cell18, strip240Cell19, strip240Cell23, strip240Cell35]⟩,
    ⟨⟨(961/3360), (641/2240)⟩, [strip240Cell13, strip240Cell14, strip240Cell15, strip240Cell20, strip240Cell22, strip240Cell23, strip240Cell35]⟩,
    ⟨⟨(641/2240), (481/1680)⟩, [strip240Cell13, strip240Cell14, strip240Cell15, strip240Cell21, strip240Cell22, strip240Cell23, strip240Cell35]⟩,
    ⟨⟨(481/1680), (1283/4480)⟩, [strip240Cell13, strip240Cell14, strip240Cell16, strip240Cell24, strip240Cell28, strip240Cell34, strip240Cell35]⟩,
    ⟨⟨(1283/4480), (55/192)⟩, [strip240Cell13, strip240Cell14, strip240Cell16, strip240Cell25, strip240Cell28, strip240Cell34, strip240Cell35]⟩,
    ⟨⟨(55/192), (3851/13440)⟩, [strip240Cell13, strip240Cell14, strip240Cell16, strip240Cell26, strip240Cell28, strip240Cell34, strip240Cell35]⟩,
    ⟨⟨(3851/13440), (321/1120)⟩, [strip240Cell13, strip240Cell14, strip240Cell16, strip240Cell27, strip240Cell28, strip240Cell34, strip240Cell35]⟩,
    ⟨⟨(321/1120), (3853/13440)⟩, [strip240Cell13, strip240Cell14, strip240Cell16, strip240Cell29, strip240Cell33, strip240Cell34, strip240Cell35]⟩,
    ⟨⟨(3853/13440), (1927/6720)⟩, [strip240Cell13, strip240Cell14, strip240Cell16, strip240Cell30, strip240Cell33, strip240Cell34, strip240Cell35]⟩,
    ⟨⟨(1927/6720), (257/896)⟩, [strip240Cell13, strip240Cell14, strip240Cell16, strip240Cell31, strip240Cell33, strip240Cell34, strip240Cell35]⟩,
    ⟨⟨(257/896), (241/840)⟩, [strip240Cell13, strip240Cell14, strip240Cell16, strip240Cell32, strip240Cell33, strip240Cell34, strip240Cell35]⟩]⟩

theorem strip240Box4_checked : strip240Box4.check 15 = true := by decide +kernel

def strip240Box5 : CountCover :=
  ⟨⟨⟨(2/7), (241/840)⟩, ⟨(38491/100000), (156639/100000)⟩, (30531/100000), (20157/25000), (769/1250), (89067/100000), (30531/100000), (5077/25000), (68930617679132549262590279040126005219438943862141/54248370407392556763339367158645366575737500000000), ⟨(2258769757/5000000000), (948566117/2000000000)⟩, ⟨(86942306716687/500000000000000), (148582448000763/200000000000000)⟩⟩,
   [⟨⟨(2/7), (961/3360)⟩, [strip240Cell36, strip240Cell39, strip240Cell41, strip240Cell42, strip240Cell44, strip240Cell46, strip240Cell49, strip240Cell50, strip240Cell56, strip240Cell57, strip240Cell58]⟩,
    ⟨⟨(961/3360), (481/1680)⟩, [strip240Cell36, strip240Cell39, strip240Cell41, strip240Cell42, strip240Cell44, strip240Cell46, strip240Cell49, strip240Cell51, strip240Cell56, strip240Cell57, strip240Cell58]⟩,
    ⟨⟨(481/1680), (2147432693283313/7500000000000000)⟩, [strip240Cell37, strip240Cell38, strip240Cell40, strip240Cell41, strip240Cell43, strip240Cell45, strip240Cell47, strip240Cell48, strip240Cell52, strip240Cell54, strip240Cell56, strip240Cell57, strip240Cell58]⟩,
    ⟨⟨(2147432693283313/7500000000000000), (321/1120)⟩, [strip240Cell38, strip240Cell40, strip240Cell41, strip240Cell43, strip240Cell45, strip240Cell47, strip240Cell48, strip240Cell52, strip240Cell54, strip240Cell56, strip240Cell57, strip240Cell58]⟩,
    ⟨⟨(321/1120), (241/840)⟩, [strip240Cell38, strip240Cell40, strip240Cell41, strip240Cell43, strip240Cell45, strip240Cell47, strip240Cell48, strip240Cell53, strip240Cell55, strip240Cell56, strip240Cell57, strip240Cell58]⟩]⟩

theorem strip240Box5_checked : strip240Box5.check 15 = true := by decide +kernel

def strip240Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip240Box0, strip240Box0_checked⟩,
   ⟨strip240Box1, strip240Box1_checked⟩,
   ⟨strip240Box2, strip240Box2_checked⟩,
   ⟨strip240Box3, strip240Box3_checked⟩,
   ⟨strip240Box4, strip240Box4_checked⟩,
   ⟨strip240Box5, strip240Box5_checked⟩]

end Sharp.Step15.CountPlacement
