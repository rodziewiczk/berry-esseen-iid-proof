module

public import Step15.Cover.Strip260

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip260Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(13/42), (87/280)⟩, ⟨(-1/2), 0⟩, strip260From0.certified 0 (by decide +kernel)⟩

def strip260Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(13/42), (87/280)⟩, ⟨0, (1/16)⟩, strip260From0.certified 1 (by decide +kernel)⟩

def strip260Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(13/42), (521/1680)⟩, ⟨(1/16), (1/8)⟩, strip260From0.certified 2 (by decide +kernel)⟩

def strip260Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(521/1680), (87/280)⟩, ⟨(1/16), (1/8)⟩, strip260From0.certified 3 (by decide +kernel)⟩

def strip260Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(13/42), (521/1680)⟩, ⟨(1/8), (3/16)⟩, strip260From0.certified 4 (by decide +kernel)⟩

def strip260Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(521/1680), (87/280)⟩, ⟨(1/8), (3/16)⟩, strip260From0.certified 5 (by decide +kernel)⟩

def strip260Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(13/42), (87/280)⟩, ⟨(-13/16), (-3/4)⟩, strip260From0.certified 6 (by decide +kernel)⟩

def strip260Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(13/42), (87/280)⟩, ⟨(-3/4), (-1/2)⟩, strip260From0.certified 7 (by decide +kernel)⟩

def strip260Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(13/42), (87/280)⟩, ⟨(-1/2), 0⟩, strip260From0.certified 8 (by decide +kernel)⟩

def strip260Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(13/42), (87/280)⟩, ⟨0, (1/16)⟩, strip260From0.certified 9 (by decide +kernel)⟩

def strip260Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(13/42), (521/1680)⟩, ⟨(1/16), (1/8)⟩, strip260From0.certified 10 (by decide +kernel)⟩

def strip260Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(521/1680), (87/280)⟩, ⟨(1/16), (1/8)⟩, strip260From0.certified 11 (by decide +kernel)⟩

def strip260Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(13/42), (521/1680)⟩, ⟨(1/8), (3/16)⟩, strip260From0.certified 12 (by decide +kernel)⟩

def strip260Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(521/1680), (87/280)⟩, ⟨(1/8), (3/16)⟩, strip260From0.certified 13 (by decide +kernel)⟩

def strip260Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(13/42), (87/280)⟩, ⟨(-13/16), (-3/4)⟩, strip260From0.certified 14 (by decide +kernel)⟩

def strip260Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(13/42), (87/280)⟩, ⟨(-3/4), (-1/2)⟩, strip260From0.certified 15 (by decide +kernel)⟩

def strip260Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(13/42), (87/280)⟩, ⟨(-1/2), 0⟩, strip260From16.certified 0 (by decide +kernel)⟩

def strip260Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(13/42), (87/280)⟩, ⟨0, (1/4)⟩, strip260From16.certified 1 (by decide +kernel)⟩

def strip260Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(13/42), (87/280)⟩, ⟨(1/4), (1/2)⟩, strip260From16.certified 2 (by decide +kernel)⟩

def strip260Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(13/42), (87/280)⟩, ⟨(-3/4), (-5/8)⟩, strip260From16.certified 3 (by decide +kernel)⟩

def strip260Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(13/42), (87/280)⟩, ⟨(-5/8), (-1/2)⟩, strip260From16.certified 4 (by decide +kernel)⟩

def strip260Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(13/42), (87/280)⟩, ⟨(-1/2), (-1/4)⟩, strip260From16.certified 5 (by decide +kernel)⟩

def strip260Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(13/42), (87/280)⟩, ⟨(-1/4), 0⟩, strip260From16.certified 6 (by decide +kernel)⟩

def strip260Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(13/42), (1387/4480)⟩, ⟨(-47/64), (-23/32)⟩, strip260From16.certified 7 (by decide +kernel)⟩

def strip260Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(1387/4480), (2081/6720)⟩, ⟨(-47/64), (-23/32)⟩, strip260From16.certified 8 (by decide +kernel)⟩

def strip260Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(2081/6720), (4163/13440)⟩, ⟨(-47/64), (-23/32)⟩, strip260From16.certified 9 (by decide +kernel)⟩

def strip260Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(4163/13440), (347/1120)⟩, ⟨(-47/64), (-23/32)⟩, strip260From16.certified 10 (by decide +kernel)⟩

def strip260Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(347/1120), (119/384)⟩, ⟨(-47/64), (-23/32)⟩, strip260From16.certified 11 (by decide +kernel)⟩

def strip260Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(119/384), (2083/6720)⟩, ⟨(-47/64), (-23/32)⟩, strip260From16.certified 12 (by decide +kernel)⟩

def strip260Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(2083/6720), (1389/4480)⟩, ⟨(-47/64), (-23/32)⟩, strip260From16.certified 13 (by decide +kernel)⟩

def strip260Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(1389/4480), (521/1680)⟩, ⟨(-47/64), (-23/32)⟩, strip260From16.certified 14 (by decide +kernel)⟩

def strip260Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(13/42), (347/1120)⟩, ⟨(-23/32), (-11/16)⟩, strip260From16.certified 15 (by decide +kernel)⟩

def strip260Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(347/1120), (521/1680)⟩, ⟨(-23/32), (-11/16)⟩, strip260From32.certified 0 (by decide +kernel)⟩

def strip260Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(521/1680), (814301127527303/2625000000000000)⟩, ⟨(-47/64), (-23/32)⟩, strip260From32.certified 1 (by decide +kernel)⟩

def strip260Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(814301127527303/2625000000000000), (58181411075329/187500000000000)⟩, ⟨(-47/64), (-23/32)⟩, strip260From32.certified 2 (by decide +kernel)⟩

def strip260Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(521/1680), (149/480)⟩, ⟨(-23/32), (-11/16)⟩, strip260From32.certified 3 (by decide +kernel)⟩

def strip260Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(149/480), (87/280)⟩, ⟨(-23/32), (-11/16)⟩, strip260From32.certified 4 (by decide +kernel)⟩

def strip260Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(13/42), (521/1680)⟩, ⟨(-11/16), (-5/8)⟩, strip260From32.certified 5 (by decide +kernel)⟩

def strip260Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(521/1680), (87/280)⟩, ⟨(-11/16), (-5/8)⟩, strip260From32.certified 6 (by decide +kernel)⟩

def strip260Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(13/42), (87/280)⟩, ⟨(-5/8), (-1/2)⟩, strip260From32.certified 7 (by decide +kernel)⟩

def strip260Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(13/42), (87/280)⟩, ⟨(-1/2), (-3/8)⟩, strip260From32.certified 8 (by decide +kernel)⟩

def strip260Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(13/42), (87/280)⟩, ⟨(-3/8), (-5/16)⟩, strip260From32.certified 9 (by decide +kernel)⟩

def strip260Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(13/42), (521/1680)⟩, ⟨(-5/16), (-9/32)⟩, strip260From32.certified 10 (by decide +kernel)⟩

def strip260Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(13/42), (521/1680)⟩, ⟨(-9/32), (-1/4)⟩, strip260From32.certified 11 (by decide +kernel)⟩

def strip260Cell44 : CountRectangle :=
  ⟨44, 5, ⟨(521/1680), (87/280)⟩, ⟨(-5/16), (-9/32)⟩, strip260From32.certified 12 (by decide +kernel)⟩

def strip260Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(521/1680), (87/280)⟩, ⟨(-9/32), (-1/4)⟩, strip260From32.certified 13 (by decide +kernel)⟩

def strip260Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(13/42), (87/280)⟩, ⟨(-1/4), 0⟩, strip260From32.certified 14 (by decide +kernel)⟩

def strip260Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(13/42), (87/280)⟩, ⟨(-3/16), (-1/8)⟩, strip260From32.certified 15 (by decide +kernel)⟩

def strip260Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(13/42), (87/280)⟩, ⟨(-1/8), 0⟩, strip260From48.certified 0 (by decide +kernel)⟩

def strip260Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(13/42), (87/280)⟩, ⟨0, (1/4)⟩, strip260From48.certified 1 (by decide +kernel)⟩

def strip260Cell50 : CountRectangle :=
  ⟨50, 6, ⟨(13/42), (87/280)⟩, ⟨(-3/4), (-1/2)⟩, strip260From48.certified 2 (by decide +kernel)⟩

def strip260Box0 : CountCover :=
  ⟨⟨⟨(13/42), (87/280)⟩, ⟨(-82479/50000), (-3111/4000)⟩, (17447/100000), (88951/100000), (4723/10000), (36323/50000), (17447/100000), (12793/100000), (29556554303822831251574039807775472826069776277839951479859/23961804150190842403241677982176162721406556113352500000000), ⟨(2311486647/5000000000), (2375932721/5000000000)⟩, ⟨(-195964554895359/250000000000000), (-7191034958817/20000000000000)⟩⟩,
   [⟨⟨(13/42), (521/1680)⟩, [strip260Cell0, strip260Cell1, strip260Cell2, strip260Cell4, strip260Cell6, strip260Cell7]⟩,
    ⟨⟨(521/1680), (87/280)⟩, [strip260Cell0, strip260Cell1, strip260Cell3, strip260Cell5, strip260Cell6, strip260Cell7]⟩]⟩

theorem strip260Box0_checked : strip260Box0.check 15 = true := by decide +kernel

def strip260Box1 : CountCover :=
  ⟨⟨⟨(13/42), (87/280)⟩, ⟨(-9973/6250), (-3111/4000)⟩, (107/625), (2789/3125), (46347/100000), (71403/100000), (107/625), (2399/20000), (29220909132089174900449649597516185212539023756575399011779/23771993824991568013527562900838995161555395938380000000000), ⟨(2311486647/5000000000), (1187392763/2500000000)⟩, ⟨(-11841868025399/15625000000000), (-7191034958817/20000000000000)⟩⟩,
   [⟨⟨(13/42), (521/1680)⟩, [strip260Cell8, strip260Cell9, strip260Cell10, strip260Cell12, strip260Cell14, strip260Cell15]⟩,
    ⟨⟨(521/1680), (87/280)⟩, [strip260Cell8, strip260Cell9, strip260Cell11, strip260Cell13, strip260Cell14, strip260Cell15]⟩]⟩

theorem strip260Box1_checked : strip260Box1.check 15 = true := by decide +kernel

def strip260Box2 : CountCover :=
  ⟨⟨⟨(13/42), (87/280)⟩, ⟨(-16561/10000), (-3111/4000)⟩, (2059/12500), (5601/6250), (46131/100000), (14269/20000), (2059/12500), (1193/10000), (12961/9600), ⟨(2311486647/5000000000), (4745021093/10000000000)⟩, ⟨(-78582294321173/100000000000000), (-7191034958817/20000000000000)⟩⟩,
   [⟨⟨(13/42), (87/280)⟩, [strip260Cell16, strip260Cell17, strip260Cell18]⟩]⟩

theorem strip260Box2_checked : strip260Box2.check 15 = true := by decide +kernel

def strip260Box3 : CountCover :=
  ⟨⟨⟨(13/42), (87/280)⟩, ⟨(-4861/6250), (7949/20000)⟩, (10433/50000), (17321/20000), (50117/100000), (75089/100000), (10433/50000), (389/2500), (1093212041242822893754799509807370934163482505505280723933/886798504372074742061921530749098256076402263511250000000), ⟨(2311486647/5000000000), (298486799/625000000)⟩, ⟨(-1450944329939/3906250000000), (2372671565251/12500000000000)⟩⟩,
   [⟨⟨(13/42), (87/280)⟩, [strip260Cell19, strip260Cell20, strip260Cell21, strip260Cell22]⟩]⟩

theorem strip260Box3_checked : strip260Box3.check 15 = true := by decide +kernel

def strip260Box4 : CountCover :=
  ⟨⟨⟨(13/42), (87/280)⟩, ⟨(-4861/6250), (7949/20000)⟩, (24229/100000), (10563/12500), (52891/100000), (77753/100000), (24229/100000), (8599/50000), (52158037243625703852197778250996772185978505286513873548201839962973127/42626558454676066192840846367621500981052533072223658206737620000000000), ⟨(2311486647/5000000000), (959840789/2000000000)⟩, ⟨(-4665786075329/12500000000000), (7629774431761/40000000000000)⟩⟩,
   [⟨⟨(13/42), (1387/4480)⟩, [strip260Cell23, strip260Cell31, strip260Cell37, strip260Cell39, strip260Cell40, strip260Cell41, strip260Cell42, strip260Cell43, strip260Cell46]⟩,
    ⟨⟨(1387/4480), (2081/6720)⟩, [strip260Cell24, strip260Cell31, strip260Cell37, strip260Cell39, strip260Cell40, strip260Cell41, strip260Cell42, strip260Cell43, strip260Cell46]⟩,
    ⟨⟨(2081/6720), (4163/13440)⟩, [strip260Cell25, strip260Cell31, strip260Cell37, strip260Cell39, strip260Cell40, strip260Cell41, strip260Cell42, strip260Cell43, strip260Cell46]⟩,
    ⟨⟨(4163/13440), (347/1120)⟩, [strip260Cell26, strip260Cell31, strip260Cell37, strip260Cell39, strip260Cell40, strip260Cell41, strip260Cell42, strip260Cell43, strip260Cell46]⟩,
    ⟨⟨(347/1120), (119/384)⟩, [strip260Cell27, strip260Cell32, strip260Cell37, strip260Cell39, strip260Cell40, strip260Cell41, strip260Cell42, strip260Cell43, strip260Cell46]⟩,
    ⟨⟨(119/384), (2083/6720)⟩, [strip260Cell28, strip260Cell32, strip260Cell37, strip260Cell39, strip260Cell40, strip260Cell41, strip260Cell42, strip260Cell43, strip260Cell46]⟩,
    ⟨⟨(2083/6720), (1389/4480)⟩, [strip260Cell29, strip260Cell32, strip260Cell37, strip260Cell39, strip260Cell40, strip260Cell41, strip260Cell42, strip260Cell43, strip260Cell46]⟩,
    ⟨⟨(1389/4480), (521/1680)⟩, [strip260Cell30, strip260Cell32, strip260Cell37, strip260Cell39, strip260Cell40, strip260Cell41, strip260Cell42, strip260Cell43, strip260Cell46]⟩,
    ⟨⟨(521/1680), (814301127527303/2625000000000000)⟩, [strip260Cell33, strip260Cell35, strip260Cell38, strip260Cell39, strip260Cell40, strip260Cell41, strip260Cell44, strip260Cell45, strip260Cell46]⟩,
    ⟨⟨(814301127527303/2625000000000000), (58181411075329/187500000000000)⟩, [strip260Cell34, strip260Cell35, strip260Cell38, strip260Cell39, strip260Cell40, strip260Cell41, strip260Cell44, strip260Cell45, strip260Cell46]⟩,
    ⟨⟨(58181411075329/187500000000000), (149/480)⟩, [strip260Cell35, strip260Cell38, strip260Cell39, strip260Cell40, strip260Cell41, strip260Cell44, strip260Cell45, strip260Cell46]⟩,
    ⟨⟨(149/480), (87/280)⟩, [strip260Cell36, strip260Cell38, strip260Cell39, strip260Cell40, strip260Cell41, strip260Cell44, strip260Cell45, strip260Cell46]⟩]⟩

theorem strip260Box4_checked : strip260Box4.check 15 = true := by decide +kernel

def strip260Box5 : CountCover :=
  ⟨⟨⟨(13/42), (87/280)⟩, ⟨(1242/3125), (31453/20000)⟩, (123/500), (84287/100000), (54319/100000), (40217/50000), (123/500), (2193/12500), (3345859094099121849690402578110654951536604660640179648882273662058247/2734980946910726669270068147780441819478750103789479162753445000000000), ⟨(2311486647/5000000000), (480178007/1000000000)⟩, ⟨(1435433207787/7812500000000), (15103038854171/20000000000000)⟩⟩,
   [⟨⟨(13/42), (87/280)⟩, [strip260Cell47, strip260Cell48, strip260Cell49, strip260Cell50]⟩]⟩

theorem strip260Box5_checked : strip260Box5.check 15 = true := by decide +kernel

def strip260Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip260Box0, strip260Box0_checked⟩,
   ⟨strip260Box1, strip260Box1_checked⟩,
   ⟨strip260Box2, strip260Box2_checked⟩,
   ⟨strip260Box3, strip260Box3_checked⟩,
   ⟨strip260Box4, strip260Box4_checked⟩,
   ⟨strip260Box5, strip260Box5_checked⟩]

end Sharp.Step15.CountPlacement
