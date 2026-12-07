module

public import Step16.Cover.Strip241

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip241Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(241/840), (121/420)⟩, ⟨(-1/2), 0⟩, strip241From0.certified 0 (by decide +kernel)⟩

def strip241Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(241/840), (121/420)⟩, ⟨0, (1/8)⟩, strip241From0.certified 1 (by decide +kernel)⟩

def strip241Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(241/840), (121/420)⟩, ⟨(1/8), (3/16)⟩, strip241From0.certified 2 (by decide +kernel)⟩

def strip241Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(241/840), (121/420)⟩, ⟨(-13/16), (-3/4)⟩, strip241From0.certified 3 (by decide +kernel)⟩

def strip241Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(4607470430697657/16000000000000000), (121/420)⟩, ⟨(1/4), (1/2)⟩, strip241From0.certified 4 (by decide +kernel)⟩

def strip241Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(241/840), (121/420)⟩, ⟨(-1/2), 0⟩, strip241From0.certified 5 (by decide +kernel)⟩

def strip241Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(241/840), (121/420)⟩, ⟨0, (1/8)⟩, strip241From0.certified 6 (by decide +kernel)⟩

def strip241Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(241/840), (23/80)⟩, ⟨(1/8), (3/16)⟩, strip241From0.certified 7 (by decide +kernel)⟩

def strip241Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(23/80), (121/420)⟩, ⟨(1/8), (5/32)⟩, strip241From0.certified 8 (by decide +kernel)⟩

def strip241Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(23/80), (967/3360)⟩, ⟨(5/32), (3/16)⟩, strip241From0.certified 9 (by decide +kernel)⟩

def strip241Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(967/3360), (121/420)⟩, ⟨(5/32), (3/16)⟩, strip241From0.certified 10 (by decide +kernel)⟩

def strip241Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(241/840), (23/80)⟩, ⟨(-13/16), (-3/4)⟩, strip241From0.certified 11 (by decide +kernel)⟩

def strip241Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(23/80), (121/420)⟩, ⟨(-13/16), (-3/4)⟩, strip241From0.certified 12 (by decide +kernel)⟩

def strip241Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(4607470430697657/16000000000000000), (121/420)⟩, ⟨(-3/4), (-1/2)⟩, strip241From0.certified 13 (by decide +kernel)⟩

def strip241Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(241/840), (23/80)⟩, ⟨(-25/32), (-3/4)⟩, strip241From0.certified 14 (by decide +kernel)⟩

def strip241Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(23/80), (121/420)⟩, ⟨(-25/32), (-3/4)⟩, strip241From0.certified 15 (by decide +kernel)⟩

def strip241Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(241/840), (121/420)⟩, ⟨(-3/4), (-1/2)⟩, strip241From16.certified 0 (by decide +kernel)⟩

def strip241Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(241/840), (121/420)⟩, ⟨(-1/2), (-1/4)⟩, strip241From16.certified 1 (by decide +kernel)⟩

def strip241Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(241/840), (121/420)⟩, ⟨(-1/4), 0⟩, strip241From16.certified 2 (by decide +kernel)⟩

def strip241Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(241/840), (23/80)⟩, ⟨(-25/32), (-3/4)⟩, strip241From16.certified 3 (by decide +kernel)⟩

def strip241Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(23/80), (121/420)⟩, ⟨(-25/32), (-3/4)⟩, strip241From16.certified 4 (by decide +kernel)⟩

def strip241Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(241/840), (121/420)⟩, ⟨(-3/4), (-1/2)⟩, strip241From16.certified 5 (by decide +kernel)⟩

def strip241Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(241/840), (121/420)⟩, ⟨(-1/2), (-1/4)⟩, strip241From16.certified 6 (by decide +kernel)⟩

def strip241Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(241/840), (121/420)⟩, ⟨(-1/4), 0⟩, strip241From16.certified 7 (by decide +kernel)⟩

def strip241Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(241/840), (4592001244895043/16000000000000000)⟩, ⟨(-1/2), (-1/4)⟩, strip241From16.certified 8 (by decide +kernel)⟩

def strip241Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(241/840), (121/420)⟩, ⟨(-1/4), 0⟩, strip241From16.certified 9 (by decide +kernel)⟩

def strip241Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(241/840), (121/420)⟩, ⟨0, (1/2)⟩, strip241From16.certified 10 (by decide +kernel)⟩

def strip241Box0 : CountCover :=
  ⟨⟨⟨(241/840), (121/420)⟩, ⟨(-33639/20000), (-79031/100000)⟩, (16731/100000), (90497/100000), (47117/100000), (73569/100000), (16731/100000), (11131/100000), (208892535072589600289512080806717355490610771847938619949654241/161699121983018319265836620387776975219690190834017300000000000), ⟨(4523167247/10000000000), (464277123/1000000000)⟩, ⟨(-15617818140597/20000000000000), (-357470430697657/1000000000000000)⟩⟩,
   [⟨⟨(241/840), (4607470430697657/16000000000000000)⟩, [strip241Cell0, strip241Cell1, strip241Cell2, strip241Cell3]⟩,
    ⟨⟨(4607470430697657/16000000000000000), (121/420)⟩, [strip241Cell0, strip241Cell1, strip241Cell2, strip241Cell3, strip241Cell4]⟩]⟩

theorem strip241Box0_checked : strip241Box0.check 16 = true := by decide +kernel

def strip241Box1 : CountCover :=
  ⟨⟨⟨(241/840), (121/420)⟩, ⟨(-42409/25000), (-79031/100000)⟩, (3847/20000), (89139/100000), (12303/25000), (75643/100000), (3847/20000), (3077/25000), (145888464954067310683665813211888177299446322608709333372321217/113551930819503553019744500119109030349149299043231350000000000), ⟨(4523167247/10000000000), (4659594907/10000000000)⟩, ⟨(-197608760410963/250000000000000), (-357470430697657/1000000000000000)⟩⟩,
   [⟨⟨(241/840), (23/80)⟩, [strip241Cell5, strip241Cell6, strip241Cell7, strip241Cell11]⟩,
    ⟨⟨(23/80), (967/3360)⟩, [strip241Cell5, strip241Cell6, strip241Cell8, strip241Cell9, strip241Cell12]⟩,
    ⟨⟨(967/3360), (4607470430697657/16000000000000000)⟩, [strip241Cell5, strip241Cell6, strip241Cell8, strip241Cell10, strip241Cell12]⟩,
    ⟨⟨(4607470430697657/16000000000000000), (121/420)⟩, [strip241Cell5, strip241Cell6, strip241Cell8, strip241Cell10, strip241Cell12, strip241Cell13]⟩]⟩

theorem strip241Box1_checked : strip241Box1.check 16 = true := by decide +kernel

def strip241Box2 : CountCover :=
  ⟨⟨⟨(241/840), (121/420)⟩, ⟨(-9879/12500), (8733/25000)⟩, (4123/20000), (88141/100000), (2517/5000), (3789/5000), (4123/20000), (557/4000), (163092342625153683249579708377988040894752312518458043223362507/126510818872539601935971593948403980819882016091793350000000000), ⟨(4523167247/10000000000), (466884083/1000000000)⟩, ⟨(-4612347855957/12500000000000), (4077298696839/25000000000000)⟩⟩,
   [⟨⟨(241/840), (23/80)⟩, [strip241Cell14, strip241Cell16, strip241Cell17, strip241Cell18]⟩,
    ⟨⟨(23/80), (121/420)⟩, [strip241Cell15, strip241Cell16, strip241Cell17, strip241Cell18]⟩]⟩

theorem strip241Box2_checked : strip241Box2.check 16 = true := by decide +kernel

def strip241Box3 : CountCover :=
  ⟨⟨⟨(241/840), (121/420)⟩, ⟨(-9879/12500), (8733/25000)⟩, (636/3125), (11049/12500), (24221/50000), (36689/50000), (636/3125), (821/6250), (41675869524630019391811117291004721811231517441864047005751349/32441645897549297945151611591575647687845517135434700000000000), ⟨(4523167247/10000000000), (4667080157/10000000000)⟩, ⟨(-46106084871003/125000000000000), (40757611011081/250000000000000)⟩⟩,
   [⟨⟨(241/840), (23/80)⟩, [strip241Cell19, strip241Cell21, strip241Cell22, strip241Cell23]⟩,
    ⟨⟨(23/80), (121/420)⟩, [strip241Cell20, strip241Cell21, strip241Cell22, strip241Cell23]⟩]⟩

theorem strip241Box3_checked : strip241Box3.check 16 = true := by decide +kernel

def strip241Box4 : CountCover :=
  ⟨⟨⟨(241/840), (121/420)⟩, ⟨(34931/100000), (4653/3125)⟩, (22103/100000), (87371/100000), (5219/10000), (2456/3125), (22103/100000), (449/3125), (456515190818078553793277423791994109498040892163536614730193251/356153055319946373092203815482914701333816266610214050000000000), ⟨(4523167247/10000000000), (37430319/80000000)⟩, ⟨(157998755104957/1000000000000000), (174163274307/250000000000)⟩⟩,
   [⟨⟨(241/840), (4592001244895043/16000000000000000)⟩, [strip241Cell24, strip241Cell25, strip241Cell26]⟩,
    ⟨⟨(4592001244895043/16000000000000000), (121/420)⟩, [strip241Cell25, strip241Cell26]⟩]⟩

theorem strip241Box4_checked : strip241Box4.check 16 = true := by decide +kernel

def strip241Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip241Box0, strip241Box0_checked⟩,
   ⟨strip241Box1, strip241Box1_checked⟩,
   ⟨strip241Box2, strip241Box2_checked⟩,
   ⟨strip241Box3, strip241Box3_checked⟩,
   ⟨strip241Box4, strip241Box4_checked⟩]

end Sharp.Step16.CountPlacement
