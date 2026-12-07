module

public import Step15.Cover.Strip259

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip259Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(37/120), (13/42)⟩, ⟨(-1/2), 0⟩, strip259From0.certified 0 (by decide +kernel)⟩

def strip259Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(37/120), (13/42)⟩, ⟨0, (1/16)⟩, strip259From0.certified 1 (by decide +kernel)⟩

def strip259Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(37/120), (173/560)⟩, ⟨(1/16), (1/8)⟩, strip259From0.certified 2 (by decide +kernel)⟩

def strip259Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(173/560), (13/42)⟩, ⟨(1/16), (1/8)⟩, strip259From0.certified 3 (by decide +kernel)⟩

def strip259Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(37/120), (173/560)⟩, ⟨(1/8), (3/16)⟩, strip259From0.certified 4 (by decide +kernel)⟩

def strip259Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(173/560), (13/42)⟩, ⟨(1/8), (5/32)⟩, strip259From0.certified 5 (by decide +kernel)⟩

def strip259Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(173/560), (1039/3360)⟩, ⟨(5/32), (3/16)⟩, strip259From0.certified 6 (by decide +kernel)⟩

def strip259Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(1039/3360), (13/42)⟩, ⟨(5/32), (3/16)⟩, strip259From0.certified 7 (by decide +kernel)⟩

def strip259Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(37/120), (173/560)⟩, ⟨(-13/16), (-3/4)⟩, strip259From0.certified 8 (by decide +kernel)⟩

def strip259Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(173/560), (13/42)⟩, ⟨(-13/16), (-3/4)⟩, strip259From0.certified 9 (by decide +kernel)⟩

def strip259Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(37/120), (13/42)⟩, ⟨(-3/4), (-1/2)⟩, strip259From0.certified 10 (by decide +kernel)⟩

def strip259Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(37/120), (13/42)⟩, ⟨(-1/2), 0⟩, strip259From0.certified 11 (by decide +kernel)⟩

def strip259Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(37/120), (13/42)⟩, ⟨0, (1/16)⟩, strip259From0.certified 12 (by decide +kernel)⟩

def strip259Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(37/120), (173/560)⟩, ⟨(1/16), (1/8)⟩, strip259From0.certified 13 (by decide +kernel)⟩

def strip259Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(173/560), (13/42)⟩, ⟨(1/16), (1/8)⟩, strip259From0.certified 14 (by decide +kernel)⟩

def strip259Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(37/120), (173/560)⟩, ⟨(1/8), (3/16)⟩, strip259From0.certified 15 (by decide +kernel)⟩

def strip259Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(173/560), (13/42)⟩, ⟨(1/8), (3/16)⟩, strip259From16.certified 0 (by decide +kernel)⟩

def strip259Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(37/120), (13/42)⟩, ⟨(-13/16), (-3/4)⟩, strip259From16.certified 1 (by decide +kernel)⟩

def strip259Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(37/120), (13/42)⟩, ⟨(-3/4), (-1/2)⟩, strip259From16.certified 2 (by decide +kernel)⟩

def strip259Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(37/120), (13/42)⟩, ⟨(-1/2), 0⟩, strip259From16.certified 3 (by decide +kernel)⟩

def strip259Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(37/120), (13/42)⟩, ⟨0, (1/8)⟩, strip259From16.certified 4 (by decide +kernel)⟩

def strip259Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(37/120), (13/42)⟩, ⟨(-7/8), (-3/4)⟩, strip259From16.certified 5 (by decide +kernel)⟩

def strip259Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(37/120), (13/42)⟩, ⟨(1/4), (1/2)⟩, strip259From16.certified 6 (by decide +kernel)⟩

def strip259Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(37/120), (13/42)⟩, ⟨(-3/4), (-5/8)⟩, strip259From16.certified 7 (by decide +kernel)⟩

def strip259Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(37/120), (13/42)⟩, ⟨(-5/8), (-1/2)⟩, strip259From16.certified 8 (by decide +kernel)⟩

def strip259Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(37/120), (13/42)⟩, ⟨(-1/2), (-1/4)⟩, strip259From16.certified 9 (by decide +kernel)⟩

def strip259Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(37/120), (13/42)⟩, ⟨(-1/4), 0⟩, strip259From16.certified 10 (by decide +kernel)⟩

def strip259Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(37/120), (13/42)⟩, ⟨(-3/4), (-1/2)⟩, strip259From16.certified 11 (by decide +kernel)⟩

def strip259Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(37/120), (13/42)⟩, ⟨(-1/2), (-1/4)⟩, strip259From16.certified 12 (by decide +kernel)⟩

def strip259Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(37/120), (13/42)⟩, ⟨(-1/4), 0⟩, strip259From16.certified 13 (by decide +kernel)⟩

def strip259Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(37/120), (13/42)⟩, ⟨(-3/4), (-1/2)⟩, strip259From16.certified 14 (by decide +kernel)⟩

def strip259Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(37/120), (13/42)⟩, ⟨(-1/2), 0⟩, strip259From16.certified 15 (by decide +kernel)⟩

def strip259Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(37/120), (36163751621293/117187500000000)⟩, ⟨(-7/32), (-3/16)⟩, strip259From32.certified 0 (by decide +kernel)⟩

def strip259Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(37/120), (13/42)⟩, ⟨(-3/16), (-1/8)⟩, strip259From32.certified 1 (by decide +kernel)⟩

def strip259Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(37/120), (13/42)⟩, ⟨(-1/8), 0⟩, strip259From32.certified 2 (by decide +kernel)⟩

def strip259Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(37/120), (13/42)⟩, ⟨0, (1/4)⟩, strip259From32.certified 3 (by decide +kernel)⟩

def strip259Cell36 : CountRectangle :=
  ⟨36, 6, ⟨(37/120), (13/42)⟩, ⟨(-3/4), (-1/2)⟩, strip259From32.certified 4 (by decide +kernel)⟩

def strip259Box0 : CountCover :=
  ⟨⟨⟨(37/120), (13/42)⟩, ⟨(-82479/50000), (-3111/4000)⟩, (8779/50000), (44451/50000), (9503/20000), (9123/12500), (8779/50000), (12823/100000), (697796338441688609057574099647204094123642928010427020717059/564475030469206122681512658578316841667067622799580000000000), ⟨(2309025167/5000000000), (4747885363/10000000000)⟩, ⟨(-391600836854877/500000000000000), (-7183377294537/20000000000000)⟩⟩,
   [⟨⟨(37/120), (173/560)⟩, [strip259Cell0, strip259Cell1, strip259Cell2, strip259Cell4, strip259Cell8, strip259Cell10]⟩,
    ⟨⟨(173/560), (1039/3360)⟩, [strip259Cell0, strip259Cell1, strip259Cell3, strip259Cell5, strip259Cell6, strip259Cell9, strip259Cell10]⟩,
    ⟨⟨(1039/3360), (13/42)⟩, [strip259Cell0, strip259Cell1, strip259Cell3, strip259Cell5, strip259Cell7, strip259Cell9, strip259Cell10]⟩]⟩

theorem strip259Box0_checked : strip259Box0.check 15 = true := by decide +kernel

def strip259Box1 : CountCover :=
  ⟨⟨⟨(37/120), (13/42)⟩, ⟨(-31999/20000), (-3111/4000)⟩, (1703/10000), (5583/6250), (46211/100000), (7129/10000), (1703/10000), (19/160), (643323662792185506139023554597604992681744037418155464012977/522165408643018393816526949266839518902512375760820000000000), ⟨(2309025167/5000000000), (2372088501/5000000000)⟩, ⟨(-75904459943499/100000000000000), (-7183377294537/20000000000000)⟩⟩,
   [⟨⟨(37/120), (173/560)⟩, [strip259Cell11, strip259Cell12, strip259Cell13, strip259Cell15, strip259Cell17, strip259Cell18]⟩,
    ⟨⟨(173/560), (13/42)⟩, [strip259Cell11, strip259Cell12, strip259Cell14, strip259Cell16, strip259Cell17, strip259Cell18]⟩]⟩

theorem strip259Box1_checked : strip259Box1.check 15 = true := by decide +kernel

def strip259Box2 : CountCover :=
  ⟨⟨⟨(37/120), (13/42)⟩, ⟨(-8301/5000), (-3111/4000)⟩, (16687/100000), (22373/25000), (5803/12500), (71797/100000), (16687/100000), (6013/50000), (12961/9600), ⟨(2309025167/5000000000), (4741766417/10000000000)⟩, ⟨(-39361403027517/50000000000000), (-7183377294537/20000000000000)⟩⟩,
   [⟨⟨(37/120), (13/42)⟩, [strip259Cell19, strip259Cell20, strip259Cell21, strip259Cell22]⟩]⟩

theorem strip259Box2_checked : strip259Box2.check 15 = true := by decide +kernel

def strip259Box3 : CountCover :=
  ⟨⟨⟨(37/120), (13/42)⟩, ⟨(-4861/6250), (7949/20000)⟩, (21023/100000), (3461/4000), (1576/3125), (15077/20000), (21023/100000), (3121/20000), (542690588408312190431019633221157226209035810533580068495097/439301720322701729593686142813685972962876199645865000000000), ⟨(2309025167/5000000000), (4772149979/10000000000)⟩, ⟨(-23197421047919/62500000000000), (37933820183071/200000000000000)⟩⟩,
   [⟨⟨(37/120), (13/42)⟩, [strip259Cell23, strip259Cell24, strip259Cell25, strip259Cell26]⟩]⟩

theorem strip259Box3_checked : strip259Box3.check 15 = true := by decide +kernel

def strip259Box4 : CountCover :=
  ⟨⟨⟨(37/120), (13/42)⟩, ⟨(-4861/6250), (7949/20000)⟩, (20089/100000), (87299/100000), (4679/10000), (17683/25000), (20089/100000), (7023/50000), (142025392638099665198642630921758112685545098934207547452774192359939/115444903764589864000092060399499365857523110917691256161880000000000), ⟨(2309025167/5000000000), (95312431/200000000)⟩, ⟨(-463313727091/1250000000000), (757638514019/4000000000000)⟩⟩,
   [⟨⟨(37/120), (13/42)⟩, [strip259Cell27, strip259Cell28, strip259Cell29]⟩]⟩

theorem strip259Box4_checked : strip259Box4.check 15 = true := by decide +kernel

def strip259Box5 : CountCover :=
  ⟨⟨⟨(37/120), (13/42)⟩, ⟨(-4861/6250), (7949/20000)⟩, (903/4000), (17101/20000), (25807/50000), (38237/50000), (903/4000), (4061/25000), (12961/9600), ⟨(2309025167/5000000000), (478297837/1000000000)⟩, ⟨(-2325005785657/6250000000000), (3801989506313/20000000000000)⟩⟩,
   [⟨⟨(37/120), (13/42)⟩, [strip259Cell30, strip259Cell31]⟩]⟩

theorem strip259Box5_checked : strip259Box5.check 15 = true := by decide +kernel

def strip259Box6 : CountCover :=
  ⟨⟨⟨(37/120), (13/42)⟩, ⟨(1242/3125), (31453/20000)⟩, (25481/100000), (2617/3125), (6913/12500), (5101/6250), (25481/100000), (9067/50000), (8729876136503959368506597924653067975287728594170190709916909018630717/7123959503427951867172548965875737846473956843700458238494252500000000), ⟨(2309025167/5000000000), (300199253/625000000)⟩, ⟨(1433904628707/7812500000000), (9442167104609/12500000000000)⟩⟩,
   [⟨⟨(37/120), (36163751621293/117187500000000)⟩, [strip259Cell32, strip259Cell33, strip259Cell34, strip259Cell35, strip259Cell36]⟩,
    ⟨⟨(36163751621293/117187500000000), (13/42)⟩, [strip259Cell33, strip259Cell34, strip259Cell35, strip259Cell36]⟩]⟩

theorem strip259Box6_checked : strip259Box6.check 15 = true := by decide +kernel

def strip259Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip259Box0, strip259Box0_checked⟩,
   ⟨strip259Box1, strip259Box1_checked⟩,
   ⟨strip259Box2, strip259Box2_checked⟩,
   ⟨strip259Box3, strip259Box3_checked⟩,
   ⟨strip259Box4, strip259Box4_checked⟩,
   ⟨strip259Box5, strip259Box5_checked⟩,
   ⟨strip259Box6, strip259Box6_checked⟩]

end Sharp.Step15.CountPlacement
