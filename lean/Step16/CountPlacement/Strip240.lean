module

public import Step16.Cover.Strip240

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip240Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(2/7), (241/840)⟩, ⟨(-1/2), 0⟩, strip240From0.certified 0 (by decide +kernel)⟩

def strip240Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(2/7), (241/840)⟩, ⟨0, (1/8)⟩, strip240From0.certified 1 (by decide +kernel)⟩

def strip240Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(2/7), (241/840)⟩, ⟨(1/8), (3/16)⟩, strip240From0.certified 2 (by decide +kernel)⟩

def strip240Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(2/7), (241/840)⟩, ⟨(-13/16), (-3/4)⟩, strip240From0.certified 3 (by decide +kernel)⟩

def strip240Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(2/7), (241/840)⟩, ⟨(-1/2), 0⟩, strip240From0.certified 4 (by decide +kernel)⟩

def strip240Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(2/7), (241/840)⟩, ⟨0, (1/8)⟩, strip240From0.certified 5 (by decide +kernel)⟩

def strip240Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(2/7), (481/1680)⟩, ⟨(1/8), (5/32)⟩, strip240From0.certified 6 (by decide +kernel)⟩

def strip240Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(2/7), (961/3360)⟩, ⟨(5/32), (3/16)⟩, strip240From0.certified 7 (by decide +kernel)⟩

def strip240Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(961/3360), (481/1680)⟩, ⟨(5/32), (3/16)⟩, strip240From0.certified 8 (by decide +kernel)⟩

def strip240Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(481/1680), (241/840)⟩, ⟨(1/8), (5/32)⟩, strip240From0.certified 9 (by decide +kernel)⟩

def strip240Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(481/1680), (321/1120)⟩, ⟨(5/32), (3/16)⟩, strip240From0.certified 10 (by decide +kernel)⟩

def strip240Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(321/1120), (241/840)⟩, ⟨(5/32), (3/16)⟩, strip240From0.certified 11 (by decide +kernel)⟩

def strip240Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(2/7), (961/3360)⟩, ⟨(-13/16), (-25/32)⟩, strip240From0.certified 12 (by decide +kernel)⟩

def strip240Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(961/3360), (481/1680)⟩, ⟨(-13/16), (-25/32)⟩, strip240From0.certified 13 (by decide +kernel)⟩

def strip240Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(2287887832665467/8000000000000000), (481/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip240From0.certified 14 (by decide +kernel)⟩

def strip240Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(481/1680), (321/1120)⟩, ⟨(-13/16), (-25/32)⟩, strip240From0.certified 15 (by decide +kernel)⟩

def strip240Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(321/1120), (241/840)⟩, ⟨(-13/16), (-25/32)⟩, strip240From16.certified 0 (by decide +kernel)⟩

def strip240Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(481/1680), (241/840)⟩, ⟨(-25/32), (-3/4)⟩, strip240From16.certified 1 (by decide +kernel)⟩

def strip240Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(2/7), (241/840)⟩, ⟨0, (1/4)⟩, strip240From16.certified 2 (by decide +kernel)⟩

def strip240Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(2/7), (241/840)⟩, ⟨(1/4), (1/2)⟩, strip240From16.certified 3 (by decide +kernel)⟩

def strip240Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(2/7), (241/840)⟩, ⟨(-1/2), 0⟩, strip240From16.certified 4 (by decide +kernel)⟩

def strip240Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(2/7), (241/840)⟩, ⟨(-13/16), (-3/4)⟩, strip240From16.certified 5 (by decide +kernel)⟩

def strip240Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(2/7), (241/840)⟩, ⟨(-3/4), (-1/2)⟩, strip240From16.certified 6 (by decide +kernel)⟩

def strip240Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(2/7), (241/840)⟩, ⟨(-1/2), 0⟩, strip240From16.certified 7 (by decide +kernel)⟩

def strip240Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(2/7), (285720637943849/1000000000000000)⟩, ⟨(-13/16), (-51/64)⟩, strip240From16.certified 8 (by decide +kernel)⟩

def strip240Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(2/7), (961/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip240From16.certified 9 (by decide +kernel)⟩

def strip240Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(961/3360), (481/1680)⟩, ⟨(-51/64), (-25/32)⟩, strip240From16.certified 10 (by decide +kernel)⟩

def strip240Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(2/7), (481/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip240From16.certified 11 (by decide +kernel)⟩

def strip240Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(481/1680), (286697200443849/1000000000000000)⟩, ⟨(-51/64), (-25/32)⟩, strip240From16.certified 12 (by decide +kernel)⟩

def strip240Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(481/1680), (241/840)⟩, ⟨(-25/32), (-3/4)⟩, strip240From16.certified 13 (by decide +kernel)⟩

def strip240Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(2/7), (241/840)⟩, ⟨(-3/4), (-1/2)⟩, strip240From16.certified 14 (by decide +kernel)⟩

def strip240Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(2/7), (241/840)⟩, ⟨(-1/2), (-1/4)⟩, strip240From16.certified 15 (by decide +kernel)⟩

def strip240Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(573395696214077/2000000000000000), (241/840)⟩, ⟨(-1/4), 0⟩, strip240From32.certified 0 (by decide +kernel)⟩

def strip240Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(2/7), (481/1680)⟩, ⟨(-9/32), (-1/4)⟩, strip240From32.certified 1 (by decide +kernel)⟩

def strip240Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(481/1680), (241/840)⟩, ⟨(-9/32), (-1/4)⟩, strip240From32.certified 2 (by decide +kernel)⟩

def strip240Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(2/7), (241/840)⟩, ⟨(-1/4), 0⟩, strip240From32.certified 3 (by decide +kernel)⟩

def strip240Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(2/7), (241/840)⟩, ⟨0, (1/4)⟩, strip240From32.certified 4 (by decide +kernel)⟩

def strip240Cell37 : CountRectangle :=
  ⟨37, 6, ⟨(2/7), (241/840)⟩, ⟨(-3/4), (-1/2)⟩, strip240From32.certified 5 (by decide +kernel)⟩

def strip240Box0 : CountCover :=
  ⟨⟨⟨(2/7), (241/840)⟩, ⟨(-33639/20000), (-79031/100000)⟩, (4227/25000), (3617/4000), (23699/50000), (36969/50000), (4227/25000), (5579/50000), (41508781422720774130580009302909775975325339766316528256151/32062354053239039968460542957208043131113962228112500000000), ⟨(2258769757/5000000000), (185540473/400000000)⟩, ⟨(-6241395971247/8000000000000), (-178512832665467/500000000000000)⟩⟩,
   [⟨⟨(2/7), (241/840)⟩, [strip240Cell0, strip240Cell1, strip240Cell2, strip240Cell3]⟩]⟩

theorem strip240Box0_checked : strip240Box0.check 16 = true := by decide +kernel

def strip240Box1 : CountCover :=
  ⟨⟨⟨(2/7), (241/840)⟩, ⟨(-42409/25000), (-79031/100000)⟩, (19509/100000), (44511/50000), (49557/100000), (75997/100000), (19509/100000), (2467/20000), (197786243545098249033624035453819665882899807835074866866979/153691037488067626105483417498040797306783652655731250000000), ⟨(2258769757/5000000000), (2328000991/5000000000)⟩, ⟨(-98728194027319/125000000000000), (-178512832665467/500000000000000)⟩⟩,
   [⟨⟨(2/7), (2287887832665467/8000000000000000)⟩, [strip240Cell4, strip240Cell5, strip240Cell6, strip240Cell7, strip240Cell12]⟩,
    ⟨⟨(2287887832665467/8000000000000000), (961/3360)⟩, [strip240Cell4, strip240Cell5, strip240Cell6, strip240Cell7, strip240Cell12, strip240Cell14]⟩,
    ⟨⟨(961/3360), (481/1680)⟩, [strip240Cell4, strip240Cell5, strip240Cell6, strip240Cell8, strip240Cell13, strip240Cell14]⟩,
    ⟨⟨(481/1680), (321/1120)⟩, [strip240Cell4, strip240Cell5, strip240Cell9, strip240Cell10, strip240Cell15, strip240Cell17]⟩,
    ⟨⟨(321/1120), (241/840)⟩, [strip240Cell4, strip240Cell5, strip240Cell9, strip240Cell11, strip240Cell16, strip240Cell17]⟩]⟩

theorem strip240Box1_checked : strip240Box1.check 16 = true := by decide +kernel

def strip240Box2 : CountCover :=
  ⟨⟨⟨(2/7), (241/840)⟩, ⟨(-9879/12500), (8733/25000)⟩, (3741/25000), (91393/100000), (40871/100000), (16427/25000), (3741/25000), (9727/100000), (1349745304042037691614932200289322753536751984555292771179/1041428084549350755964357746388224770068761540145312500000), ⟨(2258769757/5000000000), (4625396411/10000000000)⟩, ⟨(-45694291144269/125000000000000), (40393586857263/250000000000000)⟩⟩,
   [⟨⟨(2/7), (241/840)⟩, [strip240Cell18, strip240Cell19, strip240Cell20]⟩]⟩

theorem strip240Box2_checked : strip240Box2.check 16 = true := by decide +kernel

def strip240Box3 : CountCover :=
  ⟨⟨⟨(2/7), (241/840)⟩, ⟨(-9879/12500), (8733/25000)⟩, (20347/100000), (17667/20000), (627/1250), (75623/100000), (20347/100000), (3409/25000), (12961/9600), ⟨(2258769757/5000000000), (4661623049/10000000000)⟩, ⟨(-46052174101071/125000000000000), (40709954086917/250000000000000)⟩⟩,
   [⟨⟨(2/7), (241/840)⟩, [strip240Cell21, strip240Cell22, strip240Cell23]⟩]⟩

theorem strip240Box3_checked : strip240Box3.check 16 = true := by decide +kernel

def strip240Box4 : CountCover :=
  ⟨⟨⟨(2/7), (241/840)⟩, ⟨(-9879/12500), (8733/25000)⟩, (5081/25000), (8843/10000), (48299/100000), (9157/12500), (5081/25000), (2609/20000), (501901780461708564560514836218343356251052801646081541867151/389699206766996953149460792770916437385841352582018750000000), ⟨(2258769757/5000000000), (2330734431/5000000000)⟩, ⟨(-23025325443849/62500000000000), (20354303785923/125000000000000)⟩⟩,
   [⟨⟨(2/7), (285720637943849/1000000000000000)⟩, [strip240Cell24, strip240Cell25, strip240Cell27, strip240Cell30, strip240Cell31]⟩,
    ⟨⟨(285720637943849/1000000000000000), (961/3360)⟩, [strip240Cell25, strip240Cell27, strip240Cell30, strip240Cell31]⟩,
    ⟨⟨(961/3360), (481/1680)⟩, [strip240Cell26, strip240Cell27, strip240Cell30, strip240Cell31]⟩,
    ⟨⟨(481/1680), (286697200443849/1000000000000000)⟩, [strip240Cell28, strip240Cell29, strip240Cell30, strip240Cell31]⟩,
    ⟨⟨(286697200443849/1000000000000000), (573395696214077/2000000000000000)⟩, [strip240Cell29, strip240Cell30, strip240Cell31]⟩,
    ⟨⟨(573395696214077/2000000000000000), (241/840)⟩, [strip240Cell29, strip240Cell30, strip240Cell31, strip240Cell32]⟩]⟩

theorem strip240Box4_checked : strip240Box4.check 16 = true := by decide +kernel

def strip240Box5 : CountCover :=
  ⟨⟨⟨(2/7), (241/840)⟩, ⟨(34931/100000), (4653/3125)⟩, (3261/12500), (42397/50000), (56579/100000), (41647/50000), (3261/12500), (859/5000), (14396584588705075628472722813962959927493953762917/11247050182409178294440972991427909563787500000000), ⟨(2258769757/5000000000), (587493909/1250000000)⟩, ⟨(78901086381767/500000000000000), (2733609158577/3906250000000)⟩⟩,
   [⟨⟨(2/7), (481/1680)⟩, [strip240Cell33, strip240Cell35, strip240Cell36, strip240Cell37]⟩,
    ⟨⟨(481/1680), (241/840)⟩, [strip240Cell34, strip240Cell35, strip240Cell36, strip240Cell37]⟩]⟩

theorem strip240Box5_checked : strip240Box5.check 16 = true := by decide +kernel

def strip240Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip240Box0, strip240Box0_checked⟩,
   ⟨strip240Box1, strip240Box1_checked⟩,
   ⟨strip240Box2, strip240Box2_checked⟩,
   ⟨strip240Box3, strip240Box3_checked⟩,
   ⟨strip240Box4, strip240Box4_checked⟩,
   ⟨strip240Box5, strip240Box5_checked⟩]

end Sharp.Step16.CountPlacement
