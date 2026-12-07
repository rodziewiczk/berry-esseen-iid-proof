module

public import Step15.Cover.Strip264

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip264Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(11/35), (53/168)⟩, ⟨(-1/2), 0⟩, strip264From0.certified 0 (by decide +kernel)⟩

def strip264Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(11/35), (53/168)⟩, ⟨0, (1/16)⟩, strip264From0.certified 1 (by decide +kernel)⟩

def strip264Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(11/35), (529/1680)⟩, ⟨(1/16), (1/8)⟩, strip264From0.certified 2 (by decide +kernel)⟩

def strip264Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(529/1680), (53/168)⟩, ⟨(1/16), (1/8)⟩, strip264From0.certified 3 (by decide +kernel)⟩

def strip264Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(11/35), (529/1680)⟩, ⟨(1/8), (3/16)⟩, strip264From0.certified 4 (by decide +kernel)⟩

def strip264Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(529/1680), (53/168)⟩, ⟨(1/8), (3/16)⟩, strip264From0.certified 5 (by decide +kernel)⟩

def strip264Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(11/35), (53/168)⟩, ⟨(-13/16), (-3/4)⟩, strip264From0.certified 6 (by decide +kernel)⟩

def strip264Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(11/35), (53/168)⟩, ⟨(-3/4), (-1/2)⟩, strip264From0.certified 7 (by decide +kernel)⟩

def strip264Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(11/35), (53/168)⟩, ⟨(-1/2), 0⟩, strip264From0.certified 8 (by decide +kernel)⟩

def strip264Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(11/35), (53/168)⟩, ⟨0, (1/16)⟩, strip264From0.certified 9 (by decide +kernel)⟩

def strip264Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(11/35), (529/1680)⟩, ⟨(1/16), (1/8)⟩, strip264From0.certified 10 (by decide +kernel)⟩

def strip264Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(529/1680), (53/168)⟩, ⟨(1/16), (1/8)⟩, strip264From0.certified 11 (by decide +kernel)⟩

def strip264Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(11/35), (529/1680)⟩, ⟨(1/8), (5/32)⟩, strip264From0.certified 12 (by decide +kernel)⟩

def strip264Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(11/35), (151/480)⟩, ⟨(5/32), (11/64)⟩, strip264From0.certified 13 (by decide +kernel)⟩

def strip264Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(11/35), (151/480)⟩, ⟨(-53/64), (-13/16)⟩, strip264From0.certified 14 (by decide +kernel)⟩

def strip264Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(151/480), (529/1680)⟩, ⟨(5/32), (3/16)⟩, strip264From0.certified 15 (by decide +kernel)⟩

def strip264Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(529/1680), (53/168)⟩, ⟨(1/8), (5/32)⟩, strip264From16.certified 0 (by decide +kernel)⟩

def strip264Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(529/1680), (353/1120)⟩, ⟨(5/32), (3/16)⟩, strip264From16.certified 1 (by decide +kernel)⟩

def strip264Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(353/1120), (53/168)⟩, ⟨(5/32), (3/16)⟩, strip264From16.certified 2 (by decide +kernel)⟩

def strip264Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(11/35), (529/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip264From16.certified 3 (by decide +kernel)⟩

def strip264Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(529/1680), (53/168)⟩, ⟨(-13/16), (-3/4)⟩, strip264From16.certified 4 (by decide +kernel)⟩

def strip264Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(11/35), (53/168)⟩, ⟨(-3/4), (-1/2)⟩, strip264From16.certified 5 (by decide +kernel)⟩

def strip264Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(11/35), (529/1680)⟩, ⟨(-11/16), (-5/8)⟩, strip264From16.certified 6 (by decide +kernel)⟩

def strip264Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(529/1680), (53/168)⟩, ⟨(-11/16), (-5/8)⟩, strip264From16.certified 7 (by decide +kernel)⟩

def strip264Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(11/35), (53/168)⟩, ⟨(-5/8), (-1/2)⟩, strip264From16.certified 8 (by decide +kernel)⟩

def strip264Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(11/35), (53/168)⟩, ⟨(-1/2), (-3/8)⟩, strip264From16.certified 9 (by decide +kernel)⟩

def strip264Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(11/35), (53/168)⟩, ⟨(-3/8), (-5/16)⟩, strip264From16.certified 10 (by decide +kernel)⟩

def strip264Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(11/35), (529/1680)⟩, ⟨(-5/16), (-9/32)⟩, strip264From16.certified 11 (by decide +kernel)⟩

def strip264Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(11/35), (529/1680)⟩, ⟨(-9/32), (-1/4)⟩, strip264From16.certified 12 (by decide +kernel)⟩

def strip264Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(529/1680), (53/168)⟩, ⟨(-5/16), (-9/32)⟩, strip264From16.certified 13 (by decide +kernel)⟩

def strip264Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(529/1680), (53/168)⟩, ⟨(-9/32), (-1/4)⟩, strip264From16.certified 14 (by decide +kernel)⟩

def strip264Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(11/35), (53/168)⟩, ⟨(-1/4), 0⟩, strip264From16.certified 15 (by decide +kernel)⟩

def strip264Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(11/35), (53/168)⟩, ⟨(-1/4), 0⟩, strip264From32.certified 0 (by decide +kernel)⟩

def strip264Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(11/35), (53/168)⟩, ⟨0, (1/4)⟩, strip264From32.certified 1 (by decide +kernel)⟩

def strip264Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(11/35), (53/168)⟩, ⟨(1/4), (1/2)⟩, strip264From32.certified 2 (by decide +kernel)⟩

def strip264Box0 : CountCover :=
  ⟨⟨⟨(11/35), (53/168)⟩, ⟨(-82479/50000), (-3111/4000)⟩, (8583/50000), (44519/50000), (23301/50000), (35783/50000), (8583/50000), (3203/25000), (684595073521/560000000000), ⟨(4642307659/10000000000), (4768594801/10000000000)⟩, ⟨(-393308930591679/500000000000000), (-14442219127149/40000000000000)⟩⟩,
   [⟨⟨(11/35), (529/1680)⟩, [strip264Cell0, strip264Cell1, strip264Cell2, strip264Cell4, strip264Cell6, strip264Cell7]⟩,
    ⟨⟨(529/1680), (53/168)⟩, [strip264Cell0, strip264Cell1, strip264Cell3, strip264Cell5, strip264Cell6, strip264Cell7]⟩]⟩

theorem strip264Box0_checked : strip264Box0.check 15 = true := by decide +kernel

def strip264Box1 : CountCover :=
  ⟨⟨⟨(11/35), (53/168)⟩, ⟨(-82019/50000), (-3111/4000)⟩, (9169/50000), (44173/50000), (1479/3125), (36031/50000), (9169/50000), (131/1000), (487775304642533039364587423504390325742066464836998638163/400670490150325217249400817232318239978799217030000000000), ⟨(4642307659/10000000000), (2388390133/5000000000)⟩, ⟨(-195893370318527/250000000000000), (-14442219127149/40000000000000)⟩⟩,
   [⟨⟨(11/35), (151/480)⟩, [strip264Cell8, strip264Cell9, strip264Cell10, strip264Cell12, strip264Cell13, strip264Cell14, strip264Cell19, strip264Cell21]⟩,
    ⟨⟨(151/480), (529/1680)⟩, [strip264Cell8, strip264Cell9, strip264Cell10, strip264Cell12, strip264Cell15, strip264Cell19, strip264Cell21]⟩,
    ⟨⟨(529/1680), (353/1120)⟩, [strip264Cell8, strip264Cell9, strip264Cell11, strip264Cell16, strip264Cell17, strip264Cell20, strip264Cell21]⟩,
    ⟨⟨(353/1120), (53/168)⟩, [strip264Cell8, strip264Cell9, strip264Cell11, strip264Cell16, strip264Cell18, strip264Cell20, strip264Cell21]⟩]⟩

theorem strip264Box1_checked : strip264Box1.check 15 = true := by decide +kernel

def strip264Box2 : CountCover :=
  ⟨⟨⟨(11/35), (53/168)⟩, ⟨(-4861/6250), (7949/20000)⟩, (6021/25000), (84541/100000), (52371/100000), (77017/100000), (6021/25000), (17461/100000), (136660054258383977659064121432480757024948020260270574465703260706483/112522024574788199430979703618384598123367350807455159529592500000000), ⟨(4642307659/10000000000), (120417753/250000000)⟩, ⟨(-585350697333/1562500000000), (957200718597/5000000000000)⟩⟩,
   [⟨⟨(11/35), (529/1680)⟩, [strip264Cell22, strip264Cell24, strip264Cell25, strip264Cell26, strip264Cell27, strip264Cell28, strip264Cell31]⟩,
    ⟨⟨(529/1680), (53/168)⟩, [strip264Cell23, strip264Cell24, strip264Cell25, strip264Cell26, strip264Cell29, strip264Cell30, strip264Cell31]⟩]⟩

theorem strip264Box2_checked : strip264Box2.check 15 = true := by decide +kernel

def strip264Box3 : CountCover :=
  ⟨⟨⟨(11/35), (53/168)⟩, ⟨(1242/3125), (31453/20000)⟩, (5091/25000), (8697/10000), (49513/100000), (74583/100000), (5091/25000), (14651/100000), (53734704490749311136368030119100778012824264385237951305713/44188388863980055504663612017173161803700211060055000000000), ⟨(4642307659/10000000000), (4790897241/10000000000)⟩, ⟨(2882873056239/15625000000000), (150688090921173/200000000000000)⟩⟩,
   [⟨⟨(11/35), (53/168)⟩, [strip264Cell32, strip264Cell33, strip264Cell34]⟩]⟩

theorem strip264Box3_checked : strip264Box3.check 15 = true := by decide +kernel

def strip264Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip264Box0, strip264Box0_checked⟩,
   ⟨strip264Box1, strip264Box1_checked⟩,
   ⟨strip264Box2, strip264Box2_checked⟩,
   ⟨strip264Box3, strip264Box3_checked⟩]

end Sharp.Step15.CountPlacement
