module

public import Step15.Cover.Strip227

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip227Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(227/840), (19/70)⟩, ⟨(-3/4), (-1/2)⟩, strip227From0.certified 0 (by decide +kernel)⟩

def strip227Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(227/840), (19/70)⟩, ⟨(-1/2), (-3/8)⟩, strip227From0.certified 1 (by decide +kernel)⟩

def strip227Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(227/840), (19/70)⟩, ⟨(-3/8), (-5/16)⟩, strip227From0.certified 2 (by decide +kernel)⟩

def strip227Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(227/840), (19/70)⟩, ⟨(-5/16), (-1/4)⟩, strip227From0.certified 3 (by decide +kernel)⟩

def strip227Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(227/840), (19/70)⟩, ⟨(-3/4), (-1/2)⟩, strip227From0.certified 4 (by decide +kernel)⟩

def strip227Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(227/840), (19/70)⟩, ⟨(-1/2), (-1/4)⟩, strip227From0.certified 5 (by decide +kernel)⟩

def strip227Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(227/840), (1015157098885393/3750000000000000)⟩, ⟨(-3/8), (-5/16)⟩, strip227From0.certified 6 (by decide +kernel)⟩

def strip227Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(227/840), (19/70)⟩, ⟨(-5/16), (-1/4)⟩, strip227From0.certified 7 (by decide +kernel)⟩

def strip227Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(227/840), (19/70)⟩, ⟨(-1/4), 0⟩, strip227From0.certified 8 (by decide +kernel)⟩

def strip227Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(227/840), (19/70)⟩, ⟨0, (1/8)⟩, strip227From0.certified 9 (by decide +kernel)⟩

def strip227Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(227/840), (13/48)⟩, ⟨(1/8), (5/32)⟩, strip227From0.certified 10 (by decide +kernel)⟩

def strip227Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(227/840), (303/1120)⟩, ⟨(5/32), (3/16)⟩, strip227From0.certified 11 (by decide +kernel)⟩

def strip227Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(303/1120), (13/48)⟩, ⟨(5/32), (11/64)⟩, strip227From0.certified 12 (by decide +kernel)⟩

def strip227Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(303/1120), (1819/6720)⟩, ⟨(11/64), (3/16)⟩, strip227From0.certified 13 (by decide +kernel)⟩

def strip227Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(1819/6720), (13/48)⟩, ⟨(11/64), (3/16)⟩, strip227From0.certified 14 (by decide +kernel)⟩

def strip227Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(13/48), (19/70)⟩, ⟨(1/8), (5/32)⟩, strip227From0.certified 15 (by decide +kernel)⟩

def strip227Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(13/48), (911/3360)⟩, ⟨(5/32), (11/64)⟩, strip227From16.certified 0 (by decide +kernel)⟩

def strip227Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(13/48), (607/2240)⟩, ⟨(11/64), (3/16)⟩, strip227From16.certified 1 (by decide +kernel)⟩

def strip227Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(607/2240), (911/3360)⟩, ⟨(11/64), (3/16)⟩, strip227From16.certified 2 (by decide +kernel)⟩

def strip227Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(911/3360), (19/70)⟩, ⟨(5/32), (11/64)⟩, strip227From16.certified 3 (by decide +kernel)⟩

def strip227Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(911/3360), (1823/6720)⟩, ⟨(11/64), (3/16)⟩, strip227From16.certified 4 (by decide +kernel)⟩

def strip227Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(1823/6720), (19/70)⟩, ⟨(11/64), (3/16)⟩, strip227From16.certified 5 (by decide +kernel)⟩

def strip227Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(227/840), (303/1120)⟩, ⟨(-13/16), (-25/32)⟩, strip227From16.certified 6 (by decide +kernel)⟩

def strip227Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(303/1120), (13/48)⟩, ⟨(-13/16), (-25/32)⟩, strip227From16.certified 7 (by decide +kernel)⟩

def strip227Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(227/840), (13/48)⟩, ⟨(-25/32), (-3/4)⟩, strip227From16.certified 8 (by decide +kernel)⟩

def strip227Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(13/48), (911/3360)⟩, ⟨(-13/16), (-25/32)⟩, strip227From16.certified 9 (by decide +kernel)⟩

def strip227Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(911/3360), (19/70)⟩, ⟨(-13/16), (-25/32)⟩, strip227From16.certified 10 (by decide +kernel)⟩

def strip227Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(13/48), (19/70)⟩, ⟨(-25/32), (-3/4)⟩, strip227From16.certified 11 (by decide +kernel)⟩

def strip227Cell28 : CountRectangle :=
  ⟨28, 4, ⟨(227/840), (19/70)⟩, ⟨(-3/8), (-1/4)⟩, strip227From16.certified 12 (by decide +kernel)⟩

def strip227Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(227/840), (19/70)⟩, ⟨(-1/4), 0⟩, strip227From16.certified 13 (by decide +kernel)⟩

def strip227Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(227/840), (19/70)⟩, ⟨0, (1/8)⟩, strip227From16.certified 14 (by decide +kernel)⟩

def strip227Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(227/840), (19/70)⟩, ⟨(1/8), (3/16)⟩, strip227From16.certified 15 (by decide +kernel)⟩

def strip227Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(227/840), (19/70)⟩, ⟨(-13/16), (-3/4)⟩, strip227From32.certified 0 (by decide +kernel)⟩

def strip227Cell33 : CountRectangle :=
  ⟨33, 4, ⟨(227/840), (338401039912713/1250000000000000)⟩, ⟨(-3/8), (-5/16)⟩, strip227From32.certified 1 (by decide +kernel)⟩

def strip227Cell34 : CountRectangle :=
  ⟨34, 4, ⟨(227/840), (19/70)⟩, ⟨(-5/16), (-1/4)⟩, strip227From32.certified 2 (by decide +kernel)⟩

def strip227Cell35 : CountRectangle :=
  ⟨35, 4, ⟨(227/840), (19/70)⟩, ⟨(-1/4), 0⟩, strip227From32.certified 3 (by decide +kernel)⟩

def strip227Cell36 : CountRectangle :=
  ⟨36, 4, ⟨(227/840), (19/70)⟩, ⟨0, (1/8)⟩, strip227From32.certified 4 (by decide +kernel)⟩

def strip227Cell37 : CountRectangle :=
  ⟨37, 4, ⟨(227/840), (13/48)⟩, ⟨(1/8), (3/16)⟩, strip227From32.certified 5 (by decide +kernel)⟩

def strip227Cell38 : CountRectangle :=
  ⟨38, 4, ⟨(13/48), (19/70)⟩, ⟨(1/8), (3/16)⟩, strip227From32.certified 6 (by decide +kernel)⟩

def strip227Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(227/840), (303/1120)⟩, ⟨(-13/16), (-25/32)⟩, strip227From32.certified 7 (by decide +kernel)⟩

def strip227Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(303/1120), (13/48)⟩, ⟨(-13/16), (-25/32)⟩, strip227From32.certified 8 (by decide +kernel)⟩

def strip227Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(227/840), (13/48)⟩, ⟨(-25/32), (-3/4)⟩, strip227From32.certified 9 (by decide +kernel)⟩

def strip227Cell42 : CountRectangle :=
  ⟨42, 4, ⟨(13/48), (911/3360)⟩, ⟨(3/16), (13/64)⟩, strip227From32.certified 10 (by decide +kernel)⟩

def strip227Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(13/48), (911/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip227From32.certified 11 (by decide +kernel)⟩

def strip227Cell44 : CountRectangle :=
  ⟨44, 4, ⟨(911/3360), (19/70)⟩, ⟨(3/16), (13/64)⟩, strip227From32.certified 12 (by decide +kernel)⟩

def strip227Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(911/3360), (19/70)⟩, ⟨(-51/64), (-25/32)⟩, strip227From32.certified 13 (by decide +kernel)⟩

def strip227Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(13/48), (19/70)⟩, ⟨(-25/32), (-3/4)⟩, strip227From32.certified 14 (by decide +kernel)⟩

def strip227Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(227/840), (13/48)⟩, ⟨(-25/32), (-3/4)⟩, strip227From32.certified 15 (by decide +kernel)⟩

def strip227Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(13/48), (19/70)⟩, ⟨(-25/32), (-3/4)⟩, strip227From48.certified 0 (by decide +kernel)⟩

def strip227Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(227/840), (19/70)⟩, ⟨(-3/4), (-1/2)⟩, strip227From48.certified 1 (by decide +kernel)⟩

def strip227Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(227/840), (19/70)⟩, ⟨(-1/2), 0⟩, strip227From48.certified 2 (by decide +kernel)⟩

def strip227Cell51 : CountRectangle :=
  ⟨51, 5, ⟨(227/840), (13/48)⟩, ⟨(-25/32), (-3/4)⟩, strip227From48.certified 3 (by decide +kernel)⟩

def strip227Cell52 : CountRectangle :=
  ⟨52, 5, ⟨(13/48), (19/70)⟩, ⟨(-25/32), (-3/4)⟩, strip227From48.certified 4 (by decide +kernel)⟩

def strip227Cell53 : CountRectangle :=
  ⟨53, 5, ⟨(227/840), (19/70)⟩, ⟨(-3/4), (-1/2)⟩, strip227From48.certified 5 (by decide +kernel)⟩

def strip227Cell54 : CountRectangle :=
  ⟨54, 5, ⟨(227/840), (19/70)⟩, ⟨(-1/2), 0⟩, strip227From48.certified 6 (by decide +kernel)⟩

def strip227Box0 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(-8663/5000), (-80761/100000)⟩, (2881/12500), (5379/6250), (56773/100000), (42529/50000), (2881/12500), (14623/100000), (2157751350370272285459954526000411448214932779/1624357289325483961401133082089647002500000000), ⟨(888165451/2000000000), (4616496891/10000000000)⟩, ⟨(-39992712566733/50000000000000), (-71729129988211/200000000000000)⟩⟩,
   [⟨⟨(227/840), (19/70)⟩, [strip227Cell0, strip227Cell1, strip227Cell2, strip227Cell3]⟩]⟩

theorem strip227Box0_checked : strip227Box0.check 15 = true := by decide +kernel

def strip227Box1 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(-34409/20000), (-80761/100000)⟩, (2181/10000), (2721/3125), (26821/50000), (81217/100000), (2181/10000), (13077/100000), (7487577094087710450432793398687109484784314852168586036553/5651905249296568427731809870594389394274496336300000000000), ⟨(888165451/2000000000), (4607549263/10000000000)⟩, ⟨(-158541162590567/200000000000000), (-71729129988211/200000000000000)⟩⟩,
   [⟨⟨(227/840), (19/70)⟩, [strip227Cell4, strip227Cell5]⟩]⟩

theorem strip227Box1_checked : strip227Box1.check 15 = true := by decide +kernel

def strip227Box2 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(-40381/50000), (7551/20000)⟩, (23547/100000), (85717/100000), (28011/50000), (16409/20000), (23547/100000), (7443/50000), (27986611192372159466555179951451918575049562701/21079260447124687424720150901195092022500000000), ⟨(888165451/2000000000), (2310049253/5000000000)⟩, ⟨(-93282098885393/250000000000000), (17443181909403/100000000000000)⟩⟩,
   [⟨⟨(227/840), (303/1120)⟩, [strip227Cell6, strip227Cell7, strip227Cell8, strip227Cell9, strip227Cell10, strip227Cell11, strip227Cell22, strip227Cell24]⟩,
    ⟨⟨(303/1120), (1819/6720)⟩, [strip227Cell6, strip227Cell7, strip227Cell8, strip227Cell9, strip227Cell10, strip227Cell12, strip227Cell13, strip227Cell23, strip227Cell24]⟩,
    ⟨⟨(1819/6720), (1015157098885393/3750000000000000)⟩, [strip227Cell6, strip227Cell7, strip227Cell8, strip227Cell9, strip227Cell10, strip227Cell12, strip227Cell14, strip227Cell23, strip227Cell24]⟩,
    ⟨⟨(1015157098885393/3750000000000000), (13/48)⟩, [strip227Cell7, strip227Cell8, strip227Cell9, strip227Cell10, strip227Cell12, strip227Cell14, strip227Cell23, strip227Cell24]⟩,
    ⟨⟨(13/48), (607/2240)⟩, [strip227Cell7, strip227Cell8, strip227Cell9, strip227Cell15, strip227Cell16, strip227Cell17, strip227Cell25, strip227Cell27]⟩,
    ⟨⟨(607/2240), (911/3360)⟩, [strip227Cell7, strip227Cell8, strip227Cell9, strip227Cell15, strip227Cell16, strip227Cell18, strip227Cell25, strip227Cell27]⟩,
    ⟨⟨(911/3360), (1823/6720)⟩, [strip227Cell7, strip227Cell8, strip227Cell9, strip227Cell15, strip227Cell19, strip227Cell20, strip227Cell26, strip227Cell27]⟩,
    ⟨⟨(1823/6720), (19/70)⟩, [strip227Cell7, strip227Cell8, strip227Cell9, strip227Cell15, strip227Cell19, strip227Cell21, strip227Cell26, strip227Cell27]⟩]⟩

theorem strip227Box2_checked : strip227Box2.check 15 = true := by decide +kernel

def strip227Box3 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(-40381/50000), (7551/20000)⟩, (10951/50000), (10857/12500), (26399/50000), (4863/6250), (10951/50000), (3383/25000), (84066195724547578806658660883153129201409433598334151692751/63234589497380161100453565586733313733135218434155312500000), ⟨(888165451/2000000000), (4608214789/10000000000)⟩, ⟨(-186084321394609/500000000000000), (34796629871739/200000000000000)⟩⟩,
   [⟨⟨(227/840), (19/70)⟩, [strip227Cell28, strip227Cell29, strip227Cell30, strip227Cell31, strip227Cell32]⟩]⟩

theorem strip227Box3_checked : strip227Box3.check 15 = true := by decide +kernel

def strip227Box4 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(-40381/50000), (7551/20000)⟩, (23863/100000), (86351/100000), (22861/50000), (39497/50000), (23863/100000), (6979/50000), (12961/9600), ⟨(888165451/2000000000), (2311188919/5000000000)⟩, ⟨(-93328119738139/250000000000000), (17451787527369/100000000000000)⟩⟩,
   [⟨⟨(227/840), (303/1120)⟩, [strip227Cell33, strip227Cell34, strip227Cell35, strip227Cell36, strip227Cell37, strip227Cell39, strip227Cell41]⟩,
    ⟨⟨(303/1120), (338401039912713/1250000000000000)⟩, [strip227Cell33, strip227Cell34, strip227Cell35, strip227Cell36, strip227Cell37, strip227Cell40, strip227Cell41]⟩,
    ⟨⟨(338401039912713/1250000000000000), (13/48)⟩, [strip227Cell34, strip227Cell35, strip227Cell36, strip227Cell37, strip227Cell40, strip227Cell41]⟩,
    ⟨⟨(13/48), (911/3360)⟩, [strip227Cell34, strip227Cell35, strip227Cell36, strip227Cell38, strip227Cell42, strip227Cell43, strip227Cell46]⟩,
    ⟨⟨(911/3360), (19/70)⟩, [strip227Cell34, strip227Cell35, strip227Cell36, strip227Cell38, strip227Cell44, strip227Cell45, strip227Cell46]⟩]⟩

theorem strip227Box4_checked : strip227Box4.check 15 = true := by decide +kernel

def strip227Box5 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(18877/50000), (15627/10000)⟩, (23547/100000), (85717/100000), (56793/100000), (8463/10000), (23547/100000), (14963/100000), (27986611192372159466555179951451918575049562701/21079260447124687424720150901195092022500000000), ⟨(888165451/2000000000), (2310049253/5000000000)⟩, ⟨(16765899218527/100000000000000), (36099139676631/50000000000000)⟩⟩,
   [⟨⟨(227/840), (13/48)⟩, [strip227Cell47, strip227Cell49, strip227Cell50]⟩,
    ⟨⟨(13/48), (19/70)⟩, [strip227Cell48, strip227Cell49, strip227Cell50]⟩]⟩

theorem strip227Box5_checked : strip227Box5.check 15 = true := by decide +kernel

def strip227Box6 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(18877/50000), (15627/10000)⟩, (3121/12500), (8489/10000), (54959/100000), (653/800), (3121/12500), (19/125), (34458414045468917415511071607521090373939402673/26110289767990497547290510619429949342500000000), ⟨(888165451/2000000000), (4630339463/10000000000)⟩, ⟨(16765899218527/100000000000000), (72358314788301/100000000000000)⟩⟩,
   [⟨⟨(227/840), (13/48)⟩, [strip227Cell51, strip227Cell53, strip227Cell54]⟩,
    ⟨⟨(13/48), (19/70)⟩, [strip227Cell52, strip227Cell53, strip227Cell54]⟩]⟩

theorem strip227Box6_checked : strip227Box6.check 15 = true := by decide +kernel

def strip227Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip227Box0, strip227Box0_checked⟩,
   ⟨strip227Box1, strip227Box1_checked⟩,
   ⟨strip227Box2, strip227Box2_checked⟩,
   ⟨strip227Box3, strip227Box3_checked⟩,
   ⟨strip227Box4, strip227Box4_checked⟩,
   ⟨strip227Box5, strip227Box5_checked⟩,
   ⟨strip227Box6, strip227Box6_checked⟩]

end Sharp.Step15.CountPlacement
