module

public import Step15.Cover.Strip247

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip247Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(247/840), (31/105)⟩, ⟨(-1/2), 0⟩, strip247From0.certified 0 (by decide +kernel)⟩

def strip247Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(247/840), (31/105)⟩, ⟨0, (1/16)⟩, strip247From0.certified 1 (by decide +kernel)⟩

def strip247Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(36844054003279/125000000000000), (31/105)⟩, ⟨(1/16), (1/8)⟩, strip247From0.certified 2 (by decide +kernel)⟩

def strip247Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(247/840), (31/105)⟩, ⟨(-1/2), (-3/8)⟩, strip247From0.certified 3 (by decide +kernel)⟩

def strip247Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(247/840), (31/105)⟩, ⟨(-3/8), (-5/16)⟩, strip247From0.certified 4 (by decide +kernel)⟩

def strip247Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(247/840), (33/112)⟩, ⟨(-5/16), (-9/32)⟩, strip247From0.certified 5 (by decide +kernel)⟩

def strip247Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(247/840), (33/112)⟩, ⟨(-9/32), (-1/4)⟩, strip247From0.certified 6 (by decide +kernel)⟩

def strip247Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(33/112), (31/105)⟩, ⟨(-5/16), (-9/32)⟩, strip247From0.certified 7 (by decide +kernel)⟩

def strip247Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(33/112), (31/105)⟩, ⟨(-9/32), (-1/4)⟩, strip247From0.certified 8 (by decide +kernel)⟩

def strip247Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(247/840), (31/105)⟩, ⟨(-1/4), (-3/16)⟩, strip247From0.certified 9 (by decide +kernel)⟩

def strip247Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(247/840), (31/105)⟩, ⟨(-3/16), (-1/8)⟩, strip247From0.certified 10 (by decide +kernel)⟩

def strip247Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(247/840), (31/105)⟩, ⟨(-1/8), 0⟩, strip247From0.certified 11 (by decide +kernel)⟩

def strip247Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(247/840), (31/105)⟩, ⟨0, (1/16)⟩, strip247From0.certified 12 (by decide +kernel)⟩

def strip247Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(36844054003279/125000000000000), (31/105)⟩, ⟨(1/16), (5/64)⟩, strip247From0.certified 13 (by decide +kernel)⟩

def strip247Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(247/840), (31/105)⟩, ⟨0, (1/8)⟩, strip247From0.certified 14 (by decide +kernel)⟩

def strip247Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(247/840), (33/112)⟩, ⟨(1/8), (3/16)⟩, strip247From0.certified 15 (by decide +kernel)⟩

def strip247Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(33/112), (31/105)⟩, ⟨(1/8), (3/16)⟩, strip247From16.certified 0 (by decide +kernel)⟩

def strip247Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(247/840), (31/105)⟩, ⟨(-13/16), (-3/4)⟩, strip247From16.certified 1 (by decide +kernel)⟩

def strip247Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(247/840), (31/105)⟩, ⟨(-3/4), (-1/2)⟩, strip247From16.certified 2 (by decide +kernel)⟩

def strip247Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(247/840), (31/105)⟩, ⟨(-1/2), 0⟩, strip247From16.certified 3 (by decide +kernel)⟩

def strip247Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(247/840), (31/105)⟩, ⟨0, (1/4)⟩, strip247From16.certified 4 (by decide +kernel)⟩

def strip247Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(247/840), (31/105)⟩, ⟨(1/4), (1/2)⟩, strip247From16.certified 5 (by decide +kernel)⟩

def strip247Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(247/840), (31/105)⟩, ⟨(-1/2), 0⟩, strip247From16.certified 6 (by decide +kernel)⟩

def strip247Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(247/840), (31/105)⟩, ⟨0, (1/8)⟩, strip247From16.certified 7 (by decide +kernel)⟩

def strip247Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(247/840), (33/112)⟩, ⟨(1/8), (5/32)⟩, strip247From16.certified 8 (by decide +kernel)⟩

def strip247Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(247/840), (33/112)⟩, ⟨(-27/32), (-13/16)⟩, strip247From16.certified 9 (by decide +kernel)⟩

def strip247Cell26 : CountRectangle :=
  ⟨26, 4, ⟨(33/112), (31/105)⟩, ⟨(1/8), (5/32)⟩, strip247From16.certified 10 (by decide +kernel)⟩

def strip247Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(33/112), (31/105)⟩, ⟨(-27/32), (-13/16)⟩, strip247From16.certified 11 (by decide +kernel)⟩

def strip247Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(247/840), (31/105)⟩, ⟨(-13/16), (-3/4)⟩, strip247From16.certified 12 (by decide +kernel)⟩

def strip247Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(247/840), (31/105)⟩, ⟨(-3/4), (-1/2)⟩, strip247From16.certified 13 (by decide +kernel)⟩

def strip247Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(247/840), (31/105)⟩, ⟨(-1/2), 0⟩, strip247From16.certified 14 (by decide +kernel)⟩

def strip247Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(247/840), (31/105)⟩, ⟨0, (1/16)⟩, strip247From16.certified 15 (by decide +kernel)⟩

def strip247Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(247/840), (33/112)⟩, ⟨(1/16), (1/8)⟩, strip247From32.certified 0 (by decide +kernel)⟩

def strip247Cell33 : CountRectangle :=
  ⟨33, 4, ⟨(33/112), (31/105)⟩, ⟨(1/16), (1/8)⟩, strip247From32.certified 1 (by decide +kernel)⟩

def strip247Cell34 : CountRectangle :=
  ⟨34, 4, ⟨(247/840), (33/112)⟩, ⟨(1/8), (3/16)⟩, strip247From32.certified 2 (by decide +kernel)⟩

def strip247Cell35 : CountRectangle :=
  ⟨35, 4, ⟨(33/112), (31/105)⟩, ⟨(1/8), (3/16)⟩, strip247From32.certified 3 (by decide +kernel)⟩

def strip247Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(247/840), (33/112)⟩, ⟨(-13/16), (-3/4)⟩, strip247From32.certified 4 (by decide +kernel)⟩

def strip247Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(33/112), (31/105)⟩, ⟨(-13/16), (-3/4)⟩, strip247From32.certified 5 (by decide +kernel)⟩

def strip247Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(247/840), (31/105)⟩, ⟨(-3/4), (-1/2)⟩, strip247From32.certified 6 (by decide +kernel)⟩

def strip247Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(247/840), (31/105)⟩, ⟨(-1/2), 0⟩, strip247From32.certified 7 (by decide +kernel)⟩

def strip247Cell40 : CountRectangle :=
  ⟨40, 4, ⟨(247/840), (31/105)⟩, ⟨0, (1/16)⟩, strip247From32.certified 8 (by decide +kernel)⟩

def strip247Cell41 : CountRectangle :=
  ⟨41, 4, ⟨(247/840), (33/112)⟩, ⟨(1/16), (1/8)⟩, strip247From32.certified 9 (by decide +kernel)⟩

def strip247Cell42 : CountRectangle :=
  ⟨42, 4, ⟨(33/112), (31/105)⟩, ⟨(1/16), (1/8)⟩, strip247From32.certified 10 (by decide +kernel)⟩

def strip247Cell43 : CountRectangle :=
  ⟨43, 4, ⟨(247/840), (33/112)⟩, ⟨(1/8), (3/16)⟩, strip247From32.certified 11 (by decide +kernel)⟩

def strip247Cell44 : CountRectangle :=
  ⟨44, 4, ⟨(33/112), (31/105)⟩, ⟨(1/8), (3/16)⟩, strip247From32.certified 12 (by decide +kernel)⟩

def strip247Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(247/840), (989/3360)⟩, ⟨(-13/16), (-25/32)⟩, strip247From32.certified 13 (by decide +kernel)⟩

def strip247Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(989/3360), (33/112)⟩, ⟨(-13/16), (-25/32)⟩, strip247From32.certified 14 (by decide +kernel)⟩

def strip247Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(247/840), (33/112)⟩, ⟨(-25/32), (-3/4)⟩, strip247From32.certified 15 (by decide +kernel)⟩

def strip247Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(33/112), (991/3360)⟩, ⟨(-13/16), (-25/32)⟩, strip247From48.certified 0 (by decide +kernel)⟩

def strip247Cell49 : CountRectangle :=
  ⟨49, 4, ⟨(991/3360), (31/105)⟩, ⟨(3/16), (13/64)⟩, strip247From48.certified 1 (by decide +kernel)⟩

def strip247Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(991/3360), (31/105)⟩, ⟨(-51/64), (-25/32)⟩, strip247From48.certified 2 (by decide +kernel)⟩

def strip247Cell51 : CountRectangle :=
  ⟨51, 5, ⟨(33/112), (31/105)⟩, ⟨(-25/32), (-3/4)⟩, strip247From48.certified 3 (by decide +kernel)⟩

def strip247Cell52 : CountRectangle :=
  ⟨52, 5, ⟨(247/840), (31/105)⟩, ⟨(-3/4), (-1/2)⟩, strip247From48.certified 4 (by decide +kernel)⟩

def strip247Cell53 : CountRectangle :=
  ⟨53, 5, ⟨(247/840), (31/105)⟩, ⟨(-1/2), 0⟩, strip247From48.certified 5 (by decide +kernel)⟩

def strip247Cell54 : CountRectangle :=
  ⟨54, 5, ⟨(247/840), (31/105)⟩, ⟨(-1/2), (-1/4)⟩, strip247From48.certified 6 (by decide +kernel)⟩

def strip247Cell55 : CountRectangle :=
  ⟨55, 5, ⟨(247/840), (31/105)⟩, ⟨(-1/4), 0⟩, strip247From48.certified 7 (by decide +kernel)⟩

def strip247Cell56 : CountRectangle :=
  ⟨56, 5, ⟨(247/840), (31/105)⟩, ⟨0, (1/2)⟩, strip247From48.certified 8 (by decide +kernel)⟩

def strip247Cell57 : CountRectangle :=
  ⟨57, 5, ⟨(247/840), (31/105)⟩, ⟨(-1/2), 0⟩, strip247From48.certified 9 (by decide +kernel)⟩

def strip247Cell58 : CountRectangle :=
  ⟨58, 5, ⟨(247/840), (31/105)⟩, ⟨0, (1/2)⟩, strip247From48.certified 10 (by decide +kernel)⟩

def strip247Box0 : CountCover :=
  ⟨⟨⟨(247/840), (31/105)⟩, ⟨(-168509/100000), (-19687/25000)⟩, (2427/12500), (43989/50000), (25447/50000), (38931/50000), (2427/12500), (3371/25000), (6165416667071824474325797871491977588593019965748631499909291/4856362547808876851224378454726427022055882454946136250000000), ⟨(455613451/1000000000), (2350619931/5000000000)⟩, ⟨(-396100613952879/500000000000000), (-8969662009837/25000000000000)⟩⟩,
   [⟨⟨(247/840), (36844054003279/125000000000000)⟩, [strip247Cell0, strip247Cell1]⟩,
    ⟨⟨(36844054003279/125000000000000), (31/105)⟩, [strip247Cell0, strip247Cell1, strip247Cell2]⟩]⟩

theorem strip247Box0_checked : strip247Box0.check 15 = true := by decide +kernel

def strip247Box1 : CountCover :=
  ⟨⟨⟨(247/840), (31/105)⟩, ⟨(-170481/100000), (-19687/25000)⟩, (6023/25000), (84861/100000), (55649/100000), (5181/6250), (6023/25000), (13/80), (11195576470421922191532343507361153172554800436551883656127/8895969447380973357924143719126043927416832168846132812500), ⟨(455613451/1000000000), (4734278147/10000000000)⟩, ⟨(-807104472778707/1000000000000000), (-8969662009837/25000000000000)⟩⟩,
   [⟨⟨(247/840), (33/112)⟩, [strip247Cell3, strip247Cell4, strip247Cell5, strip247Cell6, strip247Cell9, strip247Cell10, strip247Cell11, strip247Cell12]⟩,
    ⟨⟨(33/112), (36844054003279/125000000000000)⟩, [strip247Cell3, strip247Cell4, strip247Cell7, strip247Cell8, strip247Cell9, strip247Cell10, strip247Cell11, strip247Cell12]⟩,
    ⟨⟨(36844054003279/125000000000000), (31/105)⟩, [strip247Cell3, strip247Cell4, strip247Cell7, strip247Cell8, strip247Cell9, strip247Cell10, strip247Cell11, strip247Cell12, strip247Cell13]⟩]⟩

theorem strip247Box1_checked : strip247Box1.check 15 = true := by decide +kernel

def strip247Box2 : CountCover :=
  ⟨⟨⟨(247/840), (31/105)⟩, ⟨(-78749/100000), (39097/100000)⟩, (16109/100000), (22499/25000), (43309/100000), (67609/100000), (16109/100000), (10877/100000), (444365545561451647723681134891984113370170628777988730868019/349467465405915949168469654024199798604497731706570000000000), ⟨(455613451/1000000000), (233886669/500000000)⟩, ⟨(-18418341297081/50000000000000), (9144267097893/50000000000000)⟩⟩,
   [⟨⟨(247/840), (33/112)⟩, [strip247Cell14, strip247Cell15, strip247Cell17, strip247Cell18, strip247Cell19]⟩,
    ⟨⟨(33/112), (31/105)⟩, [strip247Cell14, strip247Cell16, strip247Cell17, strip247Cell18, strip247Cell19]⟩]⟩

theorem strip247Box2_checked : strip247Box2.check 15 = true := by decide +kernel

def strip247Box3 : CountCover :=
  ⟨⟨⟨(247/840), (31/105)⟩, ⟨(-78749/100000), (39097/100000)⟩, (1463/10000), (2842/3125), (11097/25000), (66197/100000), (1463/10000), (403/4000), (12961/9600), ⟨(455613451/1000000000), (1166795547/2500000000)⟩, ⟨(-91883982530703/250000000000000), (45618205501059/250000000000000)⟩⟩,
   [⟨⟨(247/840), (31/105)⟩, [strip247Cell20, strip247Cell21, strip247Cell22]⟩]⟩

theorem strip247Box3_checked : strip247Box3.check 15 = true := by decide +kernel

def strip247Box4 : CountCover :=
  ⟨⟨⟨(247/840), (31/105)⟩, ⟨(-78749/100000), (39097/100000)⟩, (10751/50000), (3479/4000), (633/1250), (77511/100000), (10751/50000), (14711/100000), (12961/9600), ⟨(455613451/1000000000), (2358003547/5000000000)⟩, ⟨(-185690421322703/500000000000000), (92190864677059/500000000000000)⟩⟩,
   [⟨⟨(247/840), (33/112)⟩, [strip247Cell23, strip247Cell24, strip247Cell25, strip247Cell28, strip247Cell29, strip247Cell30]⟩,
    ⟨⟨(33/112), (31/105)⟩, [strip247Cell23, strip247Cell26, strip247Cell27, strip247Cell28, strip247Cell29, strip247Cell30]⟩]⟩

theorem strip247Box4_checked : strip247Box4.check 15 = true := by decide +kernel

def strip247Box5 : CountCover :=
  ⟨⟨⟨(247/840), (31/105)⟩, ⟨(-78749/100000), (39097/100000)⟩, (18647/100000), (44219/50000), (46881/100000), (71437/100000), (18647/100000), (6303/50000), (7497751952875286100060968701034916717252195669814120453137261/5909740912206351936259564624847679425587841544288955000000000), ⟨(455613451/1000000000), (2347892117/5000000000)⟩, ⟨(-184894156321633/500000000000000), (91795538098349/500000000000000)⟩⟩,
   [⟨⟨(247/840), (33/112)⟩, [strip247Cell31, strip247Cell32, strip247Cell34, strip247Cell36, strip247Cell38, strip247Cell39]⟩,
    ⟨⟨(33/112), (31/105)⟩, [strip247Cell31, strip247Cell33, strip247Cell35, strip247Cell37, strip247Cell38, strip247Cell39]⟩]⟩

theorem strip247Box5_checked : strip247Box5.check 15 = true := by decide +kernel

def strip247Box6 : CountCover :=
  ⟨⟨⟨(247/840), (31/105)⟩, ⟨(-78749/100000), (39097/100000)⟩, (10057/50000), (43913/50000), (40821/100000), (36091/50000), (10057/50000), (6561/50000), (15361/12000), ⟨(455613451/1000000000), (4706186309/10000000000)⟩, ⟨(-370607465647441/1000000000000000), (183997766122973/1000000000000000)⟩⟩,
   [⟨⟨(247/840), (989/3360)⟩, [strip247Cell40, strip247Cell41, strip247Cell43, strip247Cell45, strip247Cell47, strip247Cell52, strip247Cell53]⟩,
    ⟨⟨(989/3360), (33/112)⟩, [strip247Cell40, strip247Cell41, strip247Cell43, strip247Cell46, strip247Cell47, strip247Cell52, strip247Cell53]⟩,
    ⟨⟨(33/112), (991/3360)⟩, [strip247Cell40, strip247Cell42, strip247Cell44, strip247Cell48, strip247Cell51, strip247Cell52, strip247Cell53]⟩,
    ⟨⟨(991/3360), (31/105)⟩, [strip247Cell40, strip247Cell42, strip247Cell44, strip247Cell49, strip247Cell50, strip247Cell51, strip247Cell52, strip247Cell53]⟩]⟩

theorem strip247Box6_checked : strip247Box6.check 15 = true := by decide +kernel

def strip247Box7 : CountCover :=
  ⟨⟨⟨(247/840), (31/105)⟩, ⟨(4887/12500), (156941/100000)⟩, (2423/10000), (42301/50000), (7077/12500), (84171/100000), (2423/10000), (8697/50000), (9396584715948069106394995697081550258179506831489065576083/7419254542731070836212997631673396744546499328474375000000), ⟨(455613451/1000000000), (1183812421/2500000000)⟩, ⟨(2226582935037/12500000000000), (185788705164161/250000000000000)⟩⟩,
   [⟨⟨(247/840), (31/105)⟩, [strip247Cell54, strip247Cell55, strip247Cell56]⟩]⟩

theorem strip247Box7_checked : strip247Box7.check 15 = true := by decide +kernel

def strip247Box8 : CountCover :=
  ⟨⟨⟨(247/840), (31/105)⟩, ⟨(4887/12500), (146751/100000)⟩, (9283/50000), (88619/100000), (9511/20000), (18277/25000), (9283/50000), (2433/20000), (52252139062451637193128065474319630991197474227592707187583/41311053326900934827840991167272058327205564823280625000000), ⟨(455613451/1000000000), (939041843/2000000000)⟩, ⟨(2226582935037/12500000000000), (137805329502093/200000000000000)⟩⟩,
   [⟨⟨(247/840), (31/105)⟩, [strip247Cell57, strip247Cell58]⟩]⟩

theorem strip247Box8_checked : strip247Box8.check 15 = true := by decide +kernel

def strip247Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip247Box0, strip247Box0_checked⟩,
   ⟨strip247Box1, strip247Box1_checked⟩,
   ⟨strip247Box2, strip247Box2_checked⟩,
   ⟨strip247Box3, strip247Box3_checked⟩,
   ⟨strip247Box4, strip247Box4_checked⟩,
   ⟨strip247Box5, strip247Box5_checked⟩,
   ⟨strip247Box6, strip247Box6_checked⟩,
   ⟨strip247Box7, strip247Box7_checked⟩,
   ⟨strip247Box8, strip247Box8_checked⟩]

end Sharp.Step15.CountPlacement
