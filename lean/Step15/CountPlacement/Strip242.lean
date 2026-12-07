module

public import Step15.Cover.Strip242

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip242Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(121/420), (81/280)⟩, ⟨(-1/2), (-1/4)⟩, strip242From0.certified 0 (by decide +kernel)⟩

def strip242Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(121/420), (81/280)⟩, ⟨(-1/4), 0⟩, strip242From0.certified 1 (by decide +kernel)⟩

def strip242Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(121/420), (81/280)⟩, ⟨(-1/2), 0⟩, strip242From0.certified 2 (by decide +kernel)⟩

def strip242Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(121/420), (81/280)⟩, ⟨(-1/2), (-1/4)⟩, strip242From0.certified 3 (by decide +kernel)⟩

def strip242Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(121/420), (81/280)⟩, ⟨(-1/4), 0⟩, strip242From0.certified 4 (by decide +kernel)⟩

def strip242Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(121/420), (81/280)⟩, ⟨(-1/2), 0⟩, strip242From0.certified 5 (by decide +kernel)⟩

def strip242Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(121/420), (81/280)⟩, ⟨0, (1/8)⟩, strip242From0.certified 6 (by decide +kernel)⟩

def strip242Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(121/420), (81/280)⟩, ⟨(1/8), (3/16)⟩, strip242From0.certified 7 (by decide +kernel)⟩

def strip242Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(121/420), (81/280)⟩, ⟨(-13/16), (-3/4)⟩, strip242From0.certified 8 (by decide +kernel)⟩

def strip242Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(121/420), (81/280)⟩, ⟨(-3/4), (-1/2)⟩, strip242From0.certified 9 (by decide +kernel)⟩

def strip242Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(121/420), (81/280)⟩, ⟨(-1/2), 0⟩, strip242From0.certified 10 (by decide +kernel)⟩

def strip242Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(121/420), (81/280)⟩, ⟨(-1/2), 0⟩, strip242From0.certified 11 (by decide +kernel)⟩

def strip242Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(121/420), (81/280)⟩, ⟨0, (1/8)⟩, strip242From0.certified 12 (by decide +kernel)⟩

def strip242Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(121/420), (81/280)⟩, ⟨(1/8), (3/16)⟩, strip242From0.certified 13 (by decide +kernel)⟩

def strip242Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(121/420), (81/280)⟩, ⟨(-13/16), (-3/4)⟩, strip242From0.certified 14 (by decide +kernel)⟩

def strip242Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(121/420), (81/280)⟩, ⟨(-3/4), (-1/2)⟩, strip242From0.certified 15 (by decide +kernel)⟩

def strip242Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(121/420), (81/280)⟩, ⟨(-1/2), 0⟩, strip242From16.certified 0 (by decide +kernel)⟩

def strip242Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(121/420), (81/280)⟩, ⟨(-1/4), 0⟩, strip242From16.certified 1 (by decide +kernel)⟩

def strip242Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(121/420), (81/280)⟩, ⟨0, (1/16)⟩, strip242From16.certified 2 (by decide +kernel)⟩

def strip242Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(121/420), (81/280)⟩, ⟨(1/16), (1/8)⟩, strip242From16.certified 3 (by decide +kernel)⟩

def strip242Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(121/420), (97/336)⟩, ⟨(1/8), (5/32)⟩, strip242From16.certified 4 (by decide +kernel)⟩

def strip242Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(121/420), (323/1120)⟩, ⟨(5/32), (3/16)⟩, strip242From16.certified 5 (by decide +kernel)⟩

def strip242Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(323/1120), (97/336)⟩, ⟨(5/32), (3/16)⟩, strip242From16.certified 6 (by decide +kernel)⟩

def strip242Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(97/336), (81/280)⟩, ⟨(1/8), (5/32)⟩, strip242From16.certified 7 (by decide +kernel)⟩

def strip242Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(97/336), (971/3360)⟩, ⟨(5/32), (3/16)⟩, strip242From16.certified 8 (by decide +kernel)⟩

def strip242Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(971/3360), (81/280)⟩, ⟨(5/32), (3/16)⟩, strip242From16.certified 9 (by decide +kernel)⟩

def strip242Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(121/420), (97/336)⟩, ⟨(-13/16), (-3/4)⟩, strip242From16.certified 10 (by decide +kernel)⟩

def strip242Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(97/336), (81/280)⟩, ⟨(-13/16), (-3/4)⟩, strip242From16.certified 11 (by decide +kernel)⟩

def strip242Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(121/420), (81/280)⟩, ⟨(-3/4), (-1/2)⟩, strip242From16.certified 12 (by decide +kernel)⟩

def strip242Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(121/420), (81/280)⟩, ⟨(-1/2), 0⟩, strip242From16.certified 13 (by decide +kernel)⟩

def strip242Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(121/420), (4325683626129737/15000000000000000)⟩, ⟨(-5/8), (-1/2)⟩, strip242From16.certified 14 (by decide +kernel)⟩

def strip242Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(121/420), (81/280)⟩, ⟨(-1/2), (-3/8)⟩, strip242From16.certified 15 (by decide +kernel)⟩

def strip242Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(121/420), (81/280)⟩, ⟨(-3/8), (-5/16)⟩, strip242From32.certified 0 (by decide +kernel)⟩

def strip242Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(121/420), (81/280)⟩, ⟨(-5/16), (-1/4)⟩, strip242From32.certified 1 (by decide +kernel)⟩

def strip242Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(121/420), (97/336)⟩, ⟨(-1/4), (-3/16)⟩, strip242From32.certified 2 (by decide +kernel)⟩

def strip242Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(97/336), (81/280)⟩, ⟨(-1/4), (-3/16)⟩, strip242From32.certified 3 (by decide +kernel)⟩

def strip242Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(121/420), (97/336)⟩, ⟨(-3/16), (-1/8)⟩, strip242From32.certified 4 (by decide +kernel)⟩

def strip242Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(97/336), (81/280)⟩, ⟨(-3/16), (-1/8)⟩, strip242From32.certified 5 (by decide +kernel)⟩

def strip242Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(121/420), (81/280)⟩, ⟨(-1/8), 0⟩, strip242From32.certified 6 (by decide +kernel)⟩

def strip242Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(121/420), (81/280)⟩, ⟨0, (1/2)⟩, strip242From32.certified 7 (by decide +kernel)⟩

def strip242Box0 : CountCover :=
  ⟨⟨⟨(121/420), (81/280)⟩, ⟨(-85437/50000), (-15931/20000)⟩, (21081/100000), (86991/100000), (26767/50000), (40581/50000), (21081/100000), (14413/100000), (205247977247520542079934487480070428628130391240362213963756307/159941708586167631412953601546747831405394242028475300000000000), ⟨(4528756693/10000000000), (2343360247/5000000000)⟩, ⟨(-200209669422939/250000000000000), (-72147622876183/200000000000000)⟩⟩,
   [⟨⟨(121/420), (81/280)⟩, [strip242Cell0, strip242Cell1]⟩]⟩

theorem strip242Box0_checked : strip242Box0.check 15 = true := by decide +kernel

def strip242Box1 : CountCover :=
  ⟨⟨⟨(121/420), (81/280)⟩, ⟨(-162951/100000), (-15931/20000)⟩, (17757/100000), (11153/12500), (49223/100000), (75633/100000), (17757/100000), (5847/50000), (38455450260508829166721595824509425741103507420982591738862743/29936632416242046953288603850986057508685365655109700000000000), ⟨(4528756693/10000000000), (4663019299/10000000000)⟩, ⟨(-759843657791349/1000000000000000), (-72147622876183/200000000000000)⟩⟩,
   [⟨⟨(121/420), (81/280)⟩, [strip242Cell2]⟩]⟩

theorem strip242Box1_checked : strip242Box1.check 15 = true := by decide +kernel

def strip242Box2 : CountCover :=
  ⟨⟨⟨(121/420), (81/280)⟩, ⟨(-34409/20000), (-15931/20000)⟩, (859/4000), (43707/50000), (4659/10000), (19959/25000), (859/4000), (13457/100000), (42083/32000), ⟨(4528756693/10000000000), (46895219/100000000)⟩, ⟨(-1613617590571/2000000000000), (-72147622876183/200000000000000)⟩⟩,
   [⟨⟨(121/420), (81/280)⟩, [strip242Cell3, strip242Cell4]⟩]⟩

theorem strip242Box2_checked : strip242Box2.check 15 = true := by decide +kernel

def strip242Box3 : CountCover :=
  ⟨⟨⟨(121/420), (81/280)⟩, ⟨(-9957/12500), (9623/25000)⟩, (4201/25000), (89711/100000), (22653/50000), (70447/100000), (4201/25000), (11113/100000), (14615233610911139837021051921189381175679242231151733594001797/11357495178561542742473290683481799889035552900683800000000000), ⟨(4528756693/10000000000), (582025231/1250000000)⟩, ⟨(-5795225225067/15625000000000), (5600828797913/31250000000000)⟩⟩,
   [⟨⟨(121/420), (81/280)⟩, [strip242Cell5, strip242Cell6, strip242Cell7, strip242Cell8, strip242Cell9, strip242Cell10]⟩]⟩

theorem strip242Box3_checked : strip242Box3.check 15 = true := by decide +kernel

def strip242Box4 : CountCover :=
  ⟨⟨⟨(121/420), (81/280)⟩, ⟨(-9957/12500), (9623/25000)⟩, (18157/100000), (44469/50000), (48407/100000), (36617/50000), (18157/100000), (5953/50000), (725262827038168915472554517896239385474690402345038970478261/564748612337610559253803316009683111915950338835000000000000), ⟨(4528756693/10000000000), (4665877801/10000000000)⟩, ⟨(-46458145264557/125000000000000), (44899742079023/250000000000000)⟩⟩,
   [⟨⟨(121/420), (81/280)⟩, [strip242Cell11, strip242Cell12, strip242Cell13, strip242Cell14, strip242Cell15, strip242Cell16]⟩]⟩

theorem strip242Box4_checked : strip242Box4.check 15 = true := by decide +kernel

def strip242Box5 : CountCover :=
  ⟨⟨⟨(121/420), (81/280)⟩, ⟨(-9957/12500), (9623/25000)⟩, (2119/10000), (21849/25000), (8501/20000), (74763/100000), (2119/10000), (13497/100000), (42083/32000), ⟨(4528756693/10000000000), (4687495669/10000000000)⟩, ⟨(-46673394376233/125000000000000), (45107770822787/250000000000000)⟩⟩,
   [⟨⟨(121/420), (323/1120)⟩, [strip242Cell17, strip242Cell18, strip242Cell19, strip242Cell20, strip242Cell21, strip242Cell26, strip242Cell28, strip242Cell29]⟩,
    ⟨⟨(323/1120), (97/336)⟩, [strip242Cell17, strip242Cell18, strip242Cell19, strip242Cell20, strip242Cell22, strip242Cell26, strip242Cell28, strip242Cell29]⟩,
    ⟨⟨(97/336), (971/3360)⟩, [strip242Cell17, strip242Cell18, strip242Cell19, strip242Cell23, strip242Cell24, strip242Cell27, strip242Cell28, strip242Cell29]⟩,
    ⟨⟨(971/3360), (81/280)⟩, [strip242Cell17, strip242Cell18, strip242Cell19, strip242Cell23, strip242Cell25, strip242Cell27, strip242Cell28, strip242Cell29]⟩]⟩

theorem strip242Box5_checked : strip242Box5.check 15 = true := by decide +kernel

def strip242Box6 : CountCover :=
  ⟨⟨⟨(121/420), (81/280)⟩, ⟨(38491/100000), (156639/100000)⟩, (717/2500), (40887/50000), (12203/20000), (2223/2500), (717/2500), (4801/25000), (61642807202613491034224039432722171428482780320961/48652854363042898575956967508067223471900000000000), ⟨(4528756693/10000000000), (4740458731/10000000000)⟩, ⟨(174316373870263/1000000000000000), (742540715165109/1000000000000000)⟩⟩,
   [⟨⟨(121/420), (4325683626129737/15000000000000000)⟩, [strip242Cell30, strip242Cell31, strip242Cell32, strip242Cell33, strip242Cell34, strip242Cell36, strip242Cell38, strip242Cell39]⟩,
    ⟨⟨(4325683626129737/15000000000000000), (97/336)⟩, [strip242Cell31, strip242Cell32, strip242Cell33, strip242Cell34, strip242Cell36, strip242Cell38, strip242Cell39]⟩,
    ⟨⟨(97/336), (81/280)⟩, [strip242Cell31, strip242Cell32, strip242Cell33, strip242Cell35, strip242Cell37, strip242Cell38, strip242Cell39]⟩]⟩

theorem strip242Box6_checked : strip242Box6.check 15 = true := by decide +kernel

def strip242Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip242Box0, strip242Box0_checked⟩,
   ⟨strip242Box1, strip242Box1_checked⟩,
   ⟨strip242Box2, strip242Box2_checked⟩,
   ⟨strip242Box3, strip242Box3_checked⟩,
   ⟨strip242Box4, strip242Box4_checked⟩,
   ⟨strip242Box5, strip242Box5_checked⟩,
   ⟨strip242Box6, strip242Box6_checked⟩]

end Sharp.Step15.CountPlacement
