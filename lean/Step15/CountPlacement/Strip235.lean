module

public import Step15.Cover.Strip235

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip235Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(47/168), (59/210)⟩, ⟨(-3/4), (-1/2)⟩, strip235From0.certified 0 (by decide +kernel)⟩

def strip235Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(47/168), (59/210)⟩, ⟨(-1/2), (-3/8)⟩, strip235From0.certified 1 (by decide +kernel)⟩

def strip235Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(47/168), (59/210)⟩, ⟨(-3/8), (-1/4)⟩, strip235From0.certified 2 (by decide +kernel)⟩

def strip235Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(47/168), (59/210)⟩, ⟨(-1/4), 0⟩, strip235From0.certified 3 (by decide +kernel)⟩

def strip235Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(47/168), (59/210)⟩, ⟨(-3/4), (-1/2)⟩, strip235From0.certified 4 (by decide +kernel)⟩

def strip235Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(47/168), (59/210)⟩, ⟨(-1/2), (-3/8)⟩, strip235From0.certified 5 (by decide +kernel)⟩

def strip235Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(47/168), (59/210)⟩, ⟨(-3/8), (-1/4)⟩, strip235From0.certified 6 (by decide +kernel)⟩

def strip235Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(47/168), (59/210)⟩, ⟨(-1/4), 0⟩, strip235From0.certified 7 (by decide +kernel)⟩

def strip235Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(47/168), (59/210)⟩, ⟨(-1/2), 0⟩, strip235From0.certified 8 (by decide +kernel)⟩

def strip235Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(47/168), (59/210)⟩, ⟨0, (1/4)⟩, strip235From0.certified 9 (by decide +kernel)⟩

def strip235Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(47/168), (59/210)⟩, ⟨(1/4), (1/2)⟩, strip235From0.certified 10 (by decide +kernel)⟩

def strip235Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(47/168), (59/210)⟩, ⟨(-1/4), 0⟩, strip235From0.certified 11 (by decide +kernel)⟩

def strip235Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(47/168), (59/210)⟩, ⟨0, (1/8)⟩, strip235From0.certified 12 (by decide +kernel)⟩

def strip235Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(47/168), (157/560)⟩, ⟨(1/8), (5/32)⟩, strip235From0.certified 13 (by decide +kernel)⟩

def strip235Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(47/168), (941/3360)⟩, ⟨(5/32), (3/16)⟩, strip235From0.certified 14 (by decide +kernel)⟩

def strip235Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(941/3360), (157/560)⟩, ⟨(5/32), (3/16)⟩, strip235From0.certified 15 (by decide +kernel)⟩

def strip235Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(157/560), (59/210)⟩, ⟨(1/8), (5/32)⟩, strip235From16.certified 0 (by decide +kernel)⟩

def strip235Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(157/560), (943/3360)⟩, ⟨(5/32), (3/16)⟩, strip235From16.certified 1 (by decide +kernel)⟩

def strip235Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(943/3360), (59/210)⟩, ⟨(5/32), (11/64)⟩, strip235From16.certified 2 (by decide +kernel)⟩

def strip235Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(943/3360), (629/2240)⟩, ⟨(11/64), (3/16)⟩, strip235From16.certified 3 (by decide +kernel)⟩

def strip235Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(629/2240), (59/210)⟩, ⟨(11/64), (3/16)⟩, strip235From16.certified 4 (by decide +kernel)⟩

def strip235Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(47/168), (941/3360)⟩, ⟨(-13/16), (-25/32)⟩, strip235From16.certified 5 (by decide +kernel)⟩

def strip235Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(941/3360), (157/560)⟩, ⟨(-13/16), (-25/32)⟩, strip235From16.certified 6 (by decide +kernel)⟩

def strip235Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(47/168), (157/560)⟩, ⟨(-25/32), (-3/4)⟩, strip235From16.certified 7 (by decide +kernel)⟩

def strip235Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(157/560), (943/3360)⟩, ⟨(-13/16), (-25/32)⟩, strip235From16.certified 8 (by decide +kernel)⟩

def strip235Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(943/3360), (59/210)⟩, ⟨(-13/16), (-25/32)⟩, strip235From16.certified 9 (by decide +kernel)⟩

def strip235Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(157/560), (59/210)⟩, ⟨(-25/32), (-3/4)⟩, strip235From16.certified 10 (by decide +kernel)⟩

def strip235Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(47/168), (59/210)⟩, ⟨(-3/4), (-1/2)⟩, strip235From16.certified 11 (by decide +kernel)⟩

def strip235Cell28 : CountRectangle :=
  ⟨28, 4, ⟨(47/168), (59/210)⟩, ⟨(-1/4), 0⟩, strip235From16.certified 12 (by decide +kernel)⟩

def strip235Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(47/168), (59/210)⟩, ⟨0, (1/8)⟩, strip235From16.certified 13 (by decide +kernel)⟩

def strip235Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(47/168), (157/560)⟩, ⟨(1/8), (5/32)⟩, strip235From16.certified 14 (by decide +kernel)⟩

def strip235Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(47/168), (941/3360)⟩, ⟨(5/32), (3/16)⟩, strip235From16.certified 15 (by decide +kernel)⟩

def strip235Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(941/3360), (157/560)⟩, ⟨(5/32), (3/16)⟩, strip235From32.certified 0 (by decide +kernel)⟩

def strip235Cell33 : CountRectangle :=
  ⟨33, 4, ⟨(157/560), (59/210)⟩, ⟨(1/8), (5/32)⟩, strip235From32.certified 1 (by decide +kernel)⟩

def strip235Cell34 : CountRectangle :=
  ⟨34, 4, ⟨(157/560), (943/3360)⟩, ⟨(5/32), (3/16)⟩, strip235From32.certified 2 (by decide +kernel)⟩

def strip235Cell35 : CountRectangle :=
  ⟨35, 4, ⟨(943/3360), (59/210)⟩, ⟨(5/32), (11/64)⟩, strip235From32.certified 3 (by decide +kernel)⟩

def strip235Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(943/3360), (59/210)⟩, ⟨(-53/64), (-13/16)⟩, strip235From32.certified 4 (by decide +kernel)⟩

def strip235Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(47/168), (59/210)⟩, ⟨(-13/16), (-3/4)⟩, strip235From32.certified 5 (by decide +kernel)⟩

def strip235Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(47/168), (59/210)⟩, ⟨(-3/4), (-1/2)⟩, strip235From32.certified 6 (by decide +kernel)⟩

def strip235Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(47/168), (59/210)⟩, ⟨(-3/4), (-1/2)⟩, strip235From32.certified 7 (by decide +kernel)⟩

def strip235Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(47/168), (59/210)⟩, ⟨(-1/2), 0⟩, strip235From32.certified 8 (by decide +kernel)⟩

def strip235Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(47/168), (59/210)⟩, ⟨(-3/4), (-1/2)⟩, strip235From32.certified 9 (by decide +kernel)⟩

def strip235Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(47/168), (59/210)⟩, ⟨(-1/2), 0⟩, strip235From32.certified 10 (by decide +kernel)⟩

def strip235Box0 : CountCover :=
  ⟨⟨⟨(47/168), (59/210)⟩, ⟨(-170191/100000), (-15931/20000)⟩, (5453/25000), (86701/100000), (54809/100000), (8273/10000), (5453/25000), (14313/100000), (112661582715752416530536440711571290903622372392345165363554163/86433761012375800598979760676885414340550239629693175000000000), ⟨(561102683/1250000000), (930719021/2000000000)⟩, ⟨(-158400000903011/200000000000000), (-8938926842873/25000000000000)⟩⟩,
   [⟨⟨(47/168), (59/210)⟩, [strip235Cell0, strip235Cell1, strip235Cell2, strip235Cell3]⟩]⟩

theorem strip235Box0_checked : strip235Box0.check 15 = true := by decide +kernel

def strip235Box1 : CountCover :=
  ⟨⟨⟨(47/168), (59/210)⟩, ⟨(-169779/100000), (-15931/20000)⟩, (5321/25000), (87199/100000), (52019/100000), (2472/3125), (5321/25000), (6611/50000), (259820671285180789724933289542122370840522751224999648545163/200086944937100021610515644879830198334040692872862500000000), ⟨(561102683/1250000000), (581226443/1250000000)⟩, ⟨(-98680044266097/125000000000000), (-8938926842873/25000000000000)⟩⟩,
   [⟨⟨(47/168), (59/210)⟩, [strip235Cell4, strip235Cell5, strip235Cell6, strip235Cell7]⟩]⟩

theorem strip235Box1_checked : strip235Box1.check 15 = true := by decide +kernel

def strip235Box2 : CountCover :=
  ⟨⟨⟨(47/168), (59/210)⟩, ⟨(-9957/12500), (9623/25000)⟩, (7967/50000), (90407/100000), (21911/50000), (68803/100000), (7967/50000), (9983/100000), (1981093601809880835179111159055402221874420622764151007270281/1512567629401103469496912527639923993682197181883256250000000), ⟨(561102683/1250000000), (922259849/2000000000)⟩, ⟨(-9182941316493/25000000000000), (8874906526927/50000000000000)⟩⟩,
   [⟨⟨(47/168), (59/210)⟩, [strip235Cell8, strip235Cell9, strip235Cell10]⟩]⟩

theorem strip235Box2_checked : strip235Box2.check 15 = true := by decide +kernel

def strip235Box3 : CountCover :=
  ⟨⟨⟨(47/168), (59/210)⟩, ⟨(-9957/12500), (9623/25000)⟩, (21513/100000), (10863/12500), (12827/25000), (76349/100000), (21513/100000), (3443/25000), (34893838431492587245850613948692600585912792238446102457957041/26786895771164225701577788483745313829939440688939725000000000), ⟨(561102683/1250000000), (2325726449/5000000000)⟩, ⟨(-23157258252693/62500000000000), (22380465618727/125000000000000)⟩⟩,
   [⟨⟨(47/168), (941/3360)⟩, [strip235Cell11, strip235Cell12, strip235Cell13, strip235Cell14, strip235Cell21, strip235Cell23, strip235Cell27]⟩,
    ⟨⟨(941/3360), (157/560)⟩, [strip235Cell11, strip235Cell12, strip235Cell13, strip235Cell15, strip235Cell22, strip235Cell23, strip235Cell27]⟩,
    ⟨⟨(157/560), (943/3360)⟩, [strip235Cell11, strip235Cell12, strip235Cell16, strip235Cell17, strip235Cell24, strip235Cell26, strip235Cell27]⟩,
    ⟨⟨(943/3360), (629/2240)⟩, [strip235Cell11, strip235Cell12, strip235Cell16, strip235Cell18, strip235Cell19, strip235Cell25, strip235Cell26, strip235Cell27]⟩,
    ⟨⟨(629/2240), (59/210)⟩, [strip235Cell11, strip235Cell12, strip235Cell16, strip235Cell18, strip235Cell20, strip235Cell25, strip235Cell26, strip235Cell27]⟩]⟩

theorem strip235Box3_checked : strip235Box3.check 15 = true := by decide +kernel

def strip235Box4 : CountCover :=
  ⟨⟨⟨(47/168), (59/210)⟩, ⟨(-9957/12500), (9623/25000)⟩, (2871/12500), (17327/20000), (8873/20000), (15427/20000), (2871/12500), (873/6250), (12961/9600), ⟨(561102683/1250000000), (4661868087/10000000000)⟩, ⟨(-46418220542259/125000000000000), (44861156601201/250000000000000)⟩⟩,
   [⟨⟨(47/168), (941/3360)⟩, [strip235Cell28, strip235Cell29, strip235Cell30, strip235Cell31, strip235Cell37, strip235Cell38]⟩,
    ⟨⟨(941/3360), (157/560)⟩, [strip235Cell28, strip235Cell29, strip235Cell30, strip235Cell32, strip235Cell37, strip235Cell38]⟩,
    ⟨⟨(157/560), (943/3360)⟩, [strip235Cell28, strip235Cell29, strip235Cell33, strip235Cell34, strip235Cell37, strip235Cell38]⟩,
    ⟨⟨(943/3360), (59/210)⟩, [strip235Cell28, strip235Cell29, strip235Cell33, strip235Cell35, strip235Cell36, strip235Cell37, strip235Cell38]⟩]⟩

theorem strip235Box4_checked : strip235Box4.check 15 = true := by decide +kernel

def strip235Box5 : CountCover :=
  ⟨⟨⟨(47/168), (59/210)⟩, ⟨(38491/100000), (156639/100000)⟩, (23041/100000), (42921/50000), (55207/100000), (82659/100000), (23041/100000), (15213/100000), (180190396141141403828266384940569535138163100993625318242507/138383842711162853235661173844794577257487194254625000000000), ⟨(561102683/1250000000), (4662390023/10000000000)⟩, ⟨(21597403371353/125000000000000), (730312110812697/1000000000000000)⟩⟩,
   [⟨⟨(47/168), (59/210)⟩, [strip235Cell39, strip235Cell40]⟩]⟩

theorem strip235Box5_checked : strip235Box5.check 15 = true := by decide +kernel

def strip235Box6 : CountCover :=
  ⟨⟨⟨(47/168), (59/210)⟩, ⟨(38491/100000), (156639/100000)⟩, (22951/100000), (86051/100000), (52681/100000), (79209/100000), (22951/100000), (1797/12500), (3036262116428449342268158507116632994463797732401879783789761/2342206445474787975500161166767853432981322395575396875000000), ⟨(561102683/1250000000), (1165436633/2500000000)⟩, ⟨(21597403371353/125000000000000), (182552828756487/250000000000000)⟩⟩,
   [⟨⟨(47/168), (59/210)⟩, [strip235Cell41, strip235Cell42]⟩]⟩

theorem strip235Box6_checked : strip235Box6.check 15 = true := by decide +kernel

def strip235Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip235Box0, strip235Box0_checked⟩,
   ⟨strip235Box1, strip235Box1_checked⟩,
   ⟨strip235Box2, strip235Box2_checked⟩,
   ⟨strip235Box3, strip235Box3_checked⟩,
   ⟨strip235Box4, strip235Box4_checked⟩,
   ⟨strip235Box5, strip235Box5_checked⟩,
   ⟨strip235Box6, strip235Box6_checked⟩]

end Sharp.Step15.CountPlacement
