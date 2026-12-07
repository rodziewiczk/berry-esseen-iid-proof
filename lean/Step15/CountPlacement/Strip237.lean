module

public import Step15.Cover.Strip237

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip237Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(79/280), (17/60)⟩, ⟨(-3/4), (-1/2)⟩, strip237From0.certified 0 (by decide +kernel)⟩

def strip237Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(79/280), (17/60)⟩, ⟨(-1/2), (-3/8)⟩, strip237From0.certified 1 (by decide +kernel)⟩

def strip237Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(79/280), (17/60)⟩, ⟨(-3/8), (-1/4)⟩, strip237From0.certified 2 (by decide +kernel)⟩

def strip237Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(79/280), (17/60)⟩, ⟨(-1/4), 0⟩, strip237From0.certified 3 (by decide +kernel)⟩

def strip237Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(79/280), (17/60)⟩, ⟨(-3/4), (-1/2)⟩, strip237From0.certified 4 (by decide +kernel)⟩

def strip237Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(79/280), (17/60)⟩, ⟨(-1/2), (-3/8)⟩, strip237From0.certified 5 (by decide +kernel)⟩

def strip237Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(79/280), (17/60)⟩, ⟨(-3/8), (-1/4)⟩, strip237From0.certified 6 (by decide +kernel)⟩

def strip237Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(79/280), (17/60)⟩, ⟨(-1/4), 0⟩, strip237From0.certified 7 (by decide +kernel)⟩

def strip237Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(79/280), (17/60)⟩, ⟨(-1/2), 0⟩, strip237From0.certified 8 (by decide +kernel)⟩

def strip237Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(79/280), (17/60)⟩, ⟨0, (1/4)⟩, strip237From0.certified 9 (by decide +kernel)⟩

def strip237Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(79/280), (17/60)⟩, ⟨(1/4), (1/2)⟩, strip237From0.certified 10 (by decide +kernel)⟩

def strip237Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(79/280), (17/60)⟩, ⟨(-1/4), 0⟩, strip237From0.certified 11 (by decide +kernel)⟩

def strip237Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(79/280), (17/60)⟩, ⟨0, (1/8)⟩, strip237From0.certified 12 (by decide +kernel)⟩

def strip237Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(79/280), (95/336)⟩, ⟨(1/8), (3/16)⟩, strip237From0.certified 13 (by decide +kernel)⟩

def strip237Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(95/336), (17/60)⟩, ⟨(1/8), (3/16)⟩, strip237From0.certified 14 (by decide +kernel)⟩

def strip237Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(79/280), (95/336)⟩, ⟨(-13/16), (-3/4)⟩, strip237From0.certified 15 (by decide +kernel)⟩

def strip237Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(95/336), (17/60)⟩, ⟨(-13/16), (-3/4)⟩, strip237From16.certified 0 (by decide +kernel)⟩

def strip237Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(79/280), (17/60)⟩, ⟨(-3/4), (-1/2)⟩, strip237From16.certified 1 (by decide +kernel)⟩

def strip237Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(79/280), (17/60)⟩, ⟨(-1/4), 0⟩, strip237From16.certified 2 (by decide +kernel)⟩

def strip237Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(79/280), (17/60)⟩, ⟨0, (1/8)⟩, strip237From16.certified 3 (by decide +kernel)⟩

def strip237Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(79/280), (95/336)⟩, ⟨(1/8), (5/32)⟩, strip237From16.certified 4 (by decide +kernel)⟩

def strip237Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(95/336), (17/60)⟩, ⟨(1/8), (5/32)⟩, strip237From16.certified 5 (by decide +kernel)⟩

def strip237Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(2124438875208359/7500000000000000), (17/60)⟩, ⟨(5/32), (3/16)⟩, strip237From16.certified 6 (by decide +kernel)⟩

def strip237Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(79/280), (95/336)⟩, ⟨(1/8), (3/16)⟩, strip237From16.certified 7 (by decide +kernel)⟩

def strip237Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(95/336), (17/60)⟩, ⟨(1/8), (3/16)⟩, strip237From16.certified 8 (by decide +kernel)⟩

def strip237Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(79/280), (271/960)⟩, ⟨(3/16), (13/64)⟩, strip237From16.certified 9 (by decide +kernel)⟩

def strip237Cell26 : CountRectangle :=
  ⟨26, 4, ⟨(271/960), (949/3360)⟩, ⟨(3/16), (13/64)⟩, strip237From16.certified 10 (by decide +kernel)⟩

def strip237Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(79/280), (949/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip237From16.certified 11 (by decide +kernel)⟩

def strip237Cell28 : CountRectangle :=
  ⟨28, 4, ⟨(949/3360), (633/2240)⟩, ⟨(3/16), (13/64)⟩, strip237From16.certified 12 (by decide +kernel)⟩

def strip237Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(633/2240), (95/336)⟩, ⟨(3/16), (13/64)⟩, strip237From16.certified 13 (by decide +kernel)⟩

def strip237Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(949/3360), (95/336)⟩, ⟨(-51/64), (-25/32)⟩, strip237From16.certified 14 (by decide +kernel)⟩

def strip237Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(79/280), (95/336)⟩, ⟨(-25/32), (-3/4)⟩, strip237From16.certified 15 (by decide +kernel)⟩

def strip237Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(95/336), (1901/6720)⟩, ⟨(3/16), (13/64)⟩, strip237From32.certified 0 (by decide +kernel)⟩

def strip237Cell33 : CountRectangle :=
  ⟨33, 4, ⟨(1901/6720), (317/1120)⟩, ⟨(3/16), (13/64)⟩, strip237From32.certified 1 (by decide +kernel)⟩

def strip237Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(95/336), (317/1120)⟩, ⟨(-51/64), (-25/32)⟩, strip237From32.certified 2 (by decide +kernel)⟩

def strip237Cell35 : CountRectangle :=
  ⟨35, 4, ⟨(317/1120), (1903/6720)⟩, ⟨(3/16), (13/64)⟩, strip237From32.certified 3 (by decide +kernel)⟩

def strip237Cell36 : CountRectangle :=
  ⟨36, 4, ⟨(1903/6720), (17/60)⟩, ⟨(3/16), (13/64)⟩, strip237From32.certified 4 (by decide +kernel)⟩

def strip237Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(317/1120), (17/60)⟩, ⟨(-51/64), (-25/32)⟩, strip237From32.certified 5 (by decide +kernel)⟩

def strip237Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(95/336), (17/60)⟩, ⟨(-25/32), (-3/4)⟩, strip237From32.certified 6 (by decide +kernel)⟩

def strip237Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(79/280), (17/60)⟩, ⟨(-3/4), (-1/2)⟩, strip237From32.certified 7 (by decide +kernel)⟩

def strip237Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(79/280), (17/60)⟩, ⟨(-5/8), (-1/2)⟩, strip237From32.certified 8 (by decide +kernel)⟩

def strip237Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(79/280), (17/60)⟩, ⟨(-1/2), 0⟩, strip237From32.certified 9 (by decide +kernel)⟩

def strip237Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(79/280), (17/60)⟩, ⟨(-3/4), (-1/2)⟩, strip237From32.certified 10 (by decide +kernel)⟩

def strip237Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(79/280), (17/60)⟩, ⟨(-1/2), 0⟩, strip237From32.certified 11 (by decide +kernel)⟩

def strip237Box0 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(-170191/100000), (-15931/20000)⟩, (441/2000), (17297/20000), (27589/50000), (83113/100000), (441/2000), (2929/20000), (4641878113966160279833890011399300655116862729911987035453/3579605768292692425975829729556408715300319356650000000000), ⟨(4500425149/10000000000), (2333214283/5000000000)⟩, ⟨(-397092072038053/500000000000000), (-71696273048719/200000000000000)⟩⟩,
   [⟨⟨(79/280), (17/60)⟩, [strip237Cell0, strip237Cell1, strip237Cell2, strip237Cell3]⟩]⟩

theorem strip237Box0_checked : strip237Box0.check 15 = true := by decide +kernel

def strip237Box1 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(-169779/100000), (-15931/20000)⟩, (21301/100000), (87117/100000), (52339/100000), (79517/100000), (21301/100000), (2691/20000), (14262345896088398377213848223612843096666343008974043487139871/11033884466421635269776700383494695173332867597299050000000000), ⟨(4500425149/10000000000), (2330537611/5000000000)⟩, ⟨(-395676345057969/500000000000000), (-71696273048719/200000000000000)⟩⟩,
   [⟨⟨(79/280), (17/60)⟩, [strip237Cell4, strip237Cell5, strip237Cell6, strip237Cell7]⟩]⟩

theorem strip237Box1_checked : strip237Box1.check 15 = true := by decide +kernel

def strip237Box2 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(-9957/12500), (9623/25000)⟩, (8153/50000), (90143/100000), (11093/25000), (34733/50000), (8153/50000), (10349/100000), (4254271234932027750948501839652398782953194532889198377883/3266124102667237814854103606270688634252388711275000000000), ⟨(4500425149/10000000000), (4625215911/10000000000)⟩, ⟨(-46053274825827/125000000000000), (44508452711553/250000000000000)⟩⟩,
   [⟨⟨(79/280), (17/60)⟩, [strip237Cell8, strip237Cell9, strip237Cell10]⟩]⟩

theorem strip237Box2_checked : strip237Box2.check 15 = true := by decide +kernel

def strip237Box3 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(-9957/12500), (9623/25000)⟩, (4061/20000), (87671/100000), (51029/100000), (38201/50000), (4061/20000), (2617/20000), (23985983113842244451465875010402462476945096614318060593789/18484531604048310921902997034606272785831731101450000000000), ⟨(4500425149/10000000000), (4653946951/10000000000)⟩, ⟨(-46339349791107/125000000000000), (44784931509473/250000000000000)⟩⟩,
   [⟨⟨(79/280), (95/336)⟩, [strip237Cell11, strip237Cell12, strip237Cell13, strip237Cell15, strip237Cell17]⟩,
    ⟨⟨(95/336), (17/60)⟩, [strip237Cell11, strip237Cell12, strip237Cell14, strip237Cell16, strip237Cell17]⟩]⟩

theorem strip237Box3_checked : strip237Box3.check 15 = true := by decide +kernel

def strip237Box4 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(-9957/12500), (-10291/50000)⟩, (23047/100000), (86539/100000), (22171/50000), (77481/100000), (23047/100000), (569/4000), (42083/32000), ⟨(4500425149/10000000000), (1168386233/2500000000)⟩, ⟨(-11633621721981/31250000000000), (-46313875208359/500000000000000)⟩⟩,
   [⟨⟨(79/280), (95/336)⟩, [strip237Cell18, strip237Cell19, strip237Cell20]⟩,
    ⟨⟨(95/336), (2124438875208359/7500000000000000)⟩, [strip237Cell18, strip237Cell19, strip237Cell21]⟩,
    ⟨⟨(2124438875208359/7500000000000000), (17/60)⟩, [strip237Cell18, strip237Cell19, strip237Cell21, strip237Cell22]⟩]⟩

theorem strip237Box4_checked : strip237Box4.check 15 = true := by decide +kernel

def strip237Box5 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(-20583/100000), (9623/25000)⟩, (5527/25000), (21763/25000), (21859/50000), (19069/25000), (5527/25000), (1363/10000), (42083/32000), ⟨(4500425149/10000000000), (2333421427/5000000000)⟩, ⟨(-48028813231941/500000000000000), (22454514392021/125000000000000)⟩⟩,
   [⟨⟨(79/280), (271/960)⟩, [strip237Cell23, strip237Cell25, strip237Cell27, strip237Cell31, strip237Cell39]⟩,
    ⟨⟨(271/960), (949/3360)⟩, [strip237Cell23, strip237Cell26, strip237Cell27, strip237Cell31, strip237Cell39]⟩,
    ⟨⟨(949/3360), (633/2240)⟩, [strip237Cell23, strip237Cell28, strip237Cell30, strip237Cell31, strip237Cell39]⟩,
    ⟨⟨(633/2240), (95/336)⟩, [strip237Cell23, strip237Cell29, strip237Cell30, strip237Cell31, strip237Cell39]⟩,
    ⟨⟨(95/336), (1901/6720)⟩, [strip237Cell24, strip237Cell32, strip237Cell34, strip237Cell38, strip237Cell39]⟩,
    ⟨⟨(1901/6720), (317/1120)⟩, [strip237Cell24, strip237Cell33, strip237Cell34, strip237Cell38, strip237Cell39]⟩,
    ⟨⟨(317/1120), (1903/6720)⟩, [strip237Cell24, strip237Cell35, strip237Cell37, strip237Cell38, strip237Cell39]⟩,
    ⟨⟨(1903/6720), (17/60)⟩, [strip237Cell24, strip237Cell36, strip237Cell37, strip237Cell38, strip237Cell39]⟩]⟩

theorem strip237Box5_checked : strip237Box5.check 15 = true := by decide +kernel

def strip237Box6 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(38491/100000), (156639/100000)⟩, (23297/100000), (17121/20000), (6947/12500), (41521/50000), (23297/100000), (15571/100000), (60322793186106660181651103168904971862913983266885346407449/46564073091820705721164272495460709926773966631950000000000), ⟨(4500425149/10000000000), (2337663839/5000000000)⟩, ⟨(173225864410159/1000000000000000), (366169326077121/500000000000000)⟩⟩,
   [⟨⟨(79/280), (17/60)⟩, [strip237Cell40, strip237Cell41]⟩]⟩

theorem strip237Box6_checked : strip237Box6.check 15 = true := by decide +kernel

def strip237Box7 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(38491/100000), (156639/100000)⟩, (11371/50000), (86121/100000), (26397/50000), (7957/10000), (11371/50000), (1807/12500), (25172196725687296721312554519442315607906516493283649129073/19501037334119397260931585243497433820500734717650000000000), ⟨(4500425149/10000000000), (233568453/500000000)⟩, ⟨(173225864410159/1000000000000000), (36585928909467/50000000000000)⟩⟩,
   [⟨⟨(79/280), (17/60)⟩, [strip237Cell42, strip237Cell43]⟩]⟩

theorem strip237Box7_checked : strip237Box7.check 15 = true := by decide +kernel

def strip237Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip237Box0, strip237Box0_checked⟩,
   ⟨strip237Box1, strip237Box1_checked⟩,
   ⟨strip237Box2, strip237Box2_checked⟩,
   ⟨strip237Box3, strip237Box3_checked⟩,
   ⟨strip237Box4, strip237Box4_checked⟩,
   ⟨strip237Box5, strip237Box5_checked⟩,
   ⟨strip237Box6, strip237Box6_checked⟩,
   ⟨strip237Box7, strip237Box7_checked⟩]

end Sharp.Step15.CountPlacement
