module

public import Step15.Cover.Strip221

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip221Cell0 : CountRectangle :=
  ⟨0, 3, ⟨(221/840), (443/1680)⟩, ⟨(1/8), (3/16)⟩, strip221From0.certified 0 (by decide +kernel)⟩

def strip221Cell1 : CountRectangle :=
  ⟨1, 3, ⟨(443/1680), (37/140)⟩, ⟨(1/8), (3/16)⟩, strip221From0.certified 1 (by decide +kernel)⟩

def strip221Cell2 : CountRectangle :=
  ⟨2, 3, ⟨(221/840), (59/224)⟩, ⟨(3/16), (7/32)⟩, strip221From0.certified 2 (by decide +kernel)⟩

def strip221Cell3 : CountRectangle :=
  ⟨3, 3, ⟨(59/224), (443/1680)⟩, ⟨(3/16), (7/32)⟩, strip221From0.certified 3 (by decide +kernel)⟩

def strip221Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(221/840), (443/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip221From0.certified 4 (by decide +kernel)⟩

def strip221Cell5 : CountRectangle :=
  ⟨5, 3, ⟨(443/1680), (887/3360)⟩, ⟨(3/16), (7/32)⟩, strip221From0.certified 5 (by decide +kernel)⟩

def strip221Cell6 : CountRectangle :=
  ⟨6, 3, ⟨(887/3360), (37/140)⟩, ⟨(3/16), (7/32)⟩, strip221From0.certified 6 (by decide +kernel)⟩

def strip221Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(443/1680), (37/140)⟩, ⟨(-25/32), (-3/4)⟩, strip221From0.certified 7 (by decide +kernel)⟩

def strip221Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(221/840), (37/140)⟩, ⟨(-3/4), (-5/8)⟩, strip221From0.certified 8 (by decide +kernel)⟩

def strip221Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(221/840), (37/140)⟩, ⟨(-5/8), (-1/2)⟩, strip221From0.certified 9 (by decide +kernel)⟩

def strip221Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(221/840), (37/140)⟩, ⟨(-1/2), (-3/8)⟩, strip221From0.certified 10 (by decide +kernel)⟩

def strip221Cell11 : CountRectangle :=
  ⟨11, 3, ⟨(221/840), (37/140)⟩, ⟨(1/8), (3/16)⟩, strip221From0.certified 11 (by decide +kernel)⟩

def strip221Cell12 : CountRectangle :=
  ⟨12, 3, ⟨(221/840), (59/224)⟩, ⟨(3/16), (7/32)⟩, strip221From0.certified 12 (by decide +kernel)⟩

def strip221Cell13 : CountRectangle :=
  ⟨13, 3, ⟨(59/224), (443/1680)⟩, ⟨(3/16), (7/32)⟩, strip221From0.certified 13 (by decide +kernel)⟩

def strip221Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(221/840), (443/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip221From0.certified 14 (by decide +kernel)⟩

def strip221Cell15 : CountRectangle :=
  ⟨15, 3, ⟨(443/1680), (37/140)⟩, ⟨(3/16), (7/32)⟩, strip221From0.certified 15 (by decide +kernel)⟩

def strip221Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(443/1680), (37/140)⟩, ⟨(-25/32), (-3/4)⟩, strip221From16.certified 0 (by decide +kernel)⟩

def strip221Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(221/840), (37/140)⟩, ⟨(-3/4), (-1/2)⟩, strip221From16.certified 1 (by decide +kernel)⟩

def strip221Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(221/840), (37/140)⟩, ⟨(-1/2), (-3/8)⟩, strip221From16.certified 2 (by decide +kernel)⟩

def strip221Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(221/840), (37/140)⟩, ⟨(-1/2), (-3/8)⟩, strip221From16.certified 3 (by decide +kernel)⟩

def strip221Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(221/840), (37/140)⟩, ⟨(-3/8), (-5/16)⟩, strip221From16.certified 4 (by decide +kernel)⟩

def strip221Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(221/840), (37/140)⟩, ⟨(-5/16), (-1/4)⟩, strip221From16.certified 5 (by decide +kernel)⟩

def strip221Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(221/840), (37/140)⟩, ⟨(-1/4), 0⟩, strip221From16.certified 6 (by decide +kernel)⟩

def strip221Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(221/840), (37/140)⟩, ⟨0, (1/8)⟩, strip221From16.certified 7 (by decide +kernel)⟩

def strip221Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(263459375887763/1000000000000000), (37/140)⟩, ⟨(1/8), (1/4)⟩, strip221From16.certified 8 (by decide +kernel)⟩

def strip221Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(221/840), (37/140)⟩, ⟨(-1/2), (-3/8)⟩, strip221From16.certified 9 (by decide +kernel)⟩

def strip221Cell26 : CountRectangle :=
  ⟨26, 4, ⟨(221/840), (443/1680)⟩, ⟨(-3/8), (-5/16)⟩, strip221From16.certified 10 (by decide +kernel)⟩

def strip221Cell27 : CountRectangle :=
  ⟨27, 4, ⟨(443/1680), (37/140)⟩, ⟨(-3/8), (-5/16)⟩, strip221From16.certified 11 (by decide +kernel)⟩

def strip221Cell28 : CountRectangle :=
  ⟨28, 4, ⟨(221/840), (59/224)⟩, ⟨(-5/16), (-19/64)⟩, strip221From16.certified 12 (by decide +kernel)⟩

def strip221Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(221/840), (1769/6720)⟩, ⟨(-19/64), (-9/32)⟩, strip221From16.certified 13 (by decide +kernel)⟩

def strip221Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(1769/6720), (59/224)⟩, ⟨(-19/64), (-9/32)⟩, strip221From16.certified 14 (by decide +kernel)⟩

def strip221Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(59/224), (443/1680)⟩, ⟨(-5/16), (-19/64)⟩, strip221From16.certified 15 (by decide +kernel)⟩

def strip221Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(59/224), (253/960)⟩, ⟨(-19/64), (-9/32)⟩, strip221From32.certified 0 (by decide +kernel)⟩

def strip221Cell33 : CountRectangle :=
  ⟨33, 4, ⟨(253/960), (443/1680)⟩, ⟨(-19/64), (-9/32)⟩, strip221From32.certified 1 (by decide +kernel)⟩

def strip221Cell34 : CountRectangle :=
  ⟨34, 4, ⟨(221/840), (59/224)⟩, ⟨(-9/32), (-1/4)⟩, strip221From32.certified 2 (by decide +kernel)⟩

def strip221Cell35 : CountRectangle :=
  ⟨35, 4, ⟨(59/224), (443/1680)⟩, ⟨(-9/32), (-1/4)⟩, strip221From32.certified 3 (by decide +kernel)⟩

def strip221Cell36 : CountRectangle :=
  ⟨36, 4, ⟨(443/1680), (887/3360)⟩, ⟨(-5/16), (-19/64)⟩, strip221From32.certified 4 (by decide +kernel)⟩

def strip221Cell37 : CountRectangle :=
  ⟨37, 4, ⟨(443/1680), (591/2240)⟩, ⟨(-19/64), (-9/32)⟩, strip221From32.certified 5 (by decide +kernel)⟩

def strip221Cell38 : CountRectangle :=
  ⟨38, 4, ⟨(591/2240), (887/3360)⟩, ⟨(-19/64), (-9/32)⟩, strip221From32.certified 6 (by decide +kernel)⟩

def strip221Cell39 : CountRectangle :=
  ⟨39, 4, ⟨(887/3360), (37/140)⟩, ⟨(-5/16), (-19/64)⟩, strip221From32.certified 7 (by decide +kernel)⟩

def strip221Cell40 : CountRectangle :=
  ⟨40, 4, ⟨(887/3360), (355/1344)⟩, ⟨(-19/64), (-9/32)⟩, strip221From32.certified 8 (by decide +kernel)⟩

def strip221Cell41 : CountRectangle :=
  ⟨41, 4, ⟨(355/1344), (37/140)⟩, ⟨(-19/64), (-9/32)⟩, strip221From32.certified 9 (by decide +kernel)⟩

def strip221Cell42 : CountRectangle :=
  ⟨42, 4, ⟨(443/1680), (887/3360)⟩, ⟨(-9/32), (-1/4)⟩, strip221From32.certified 10 (by decide +kernel)⟩

def strip221Cell43 : CountRectangle :=
  ⟨43, 4, ⟨(887/3360), (37/140)⟩, ⟨(-9/32), (-1/4)⟩, strip221From32.certified 11 (by decide +kernel)⟩

def strip221Cell44 : CountRectangle :=
  ⟨44, 4, ⟨(221/840), (443/1680)⟩, ⟨(-1/4), (-3/16)⟩, strip221From32.certified 12 (by decide +kernel)⟩

def strip221Cell45 : CountRectangle :=
  ⟨45, 4, ⟨(443/1680), (37/140)⟩, ⟨(-1/4), (-3/16)⟩, strip221From32.certified 13 (by decide +kernel)⟩

def strip221Cell46 : CountRectangle :=
  ⟨46, 4, ⟨(221/840), (37/140)⟩, ⟨(-3/16), (-1/8)⟩, strip221From32.certified 14 (by decide +kernel)⟩

def strip221Cell47 : CountRectangle :=
  ⟨47, 4, ⟨(221/840), (37/140)⟩, ⟨(-1/8), 0⟩, strip221From32.certified 15 (by decide +kernel)⟩

def strip221Cell48 : CountRectangle :=
  ⟨48, 4, ⟨(221/840), (37/140)⟩, ⟨0, (1/8)⟩, strip221From48.certified 0 (by decide +kernel)⟩

def strip221Cell49 : CountRectangle :=
  ⟨49, 4, ⟨(131712303094099/500000000000000), (37/140)⟩, ⟨(1/8), (3/16)⟩, strip221From48.certified 1 (by decide +kernel)⟩

def strip221Cell50 : CountRectangle :=
  ⟨50, 4, ⟨(221/840), (131958799152473/500000000000000)⟩, ⟨0, (1/8)⟩, strip221From48.certified 2 (by decide +kernel)⟩

def strip221Cell51 : CountRectangle :=
  ⟨51, 4, ⟨(221/840), (37/140)⟩, ⟨(1/8), (3/16)⟩, strip221From48.certified 3 (by decide +kernel)⟩

def strip221Cell52 : CountRectangle :=
  ⟨52, 5, ⟨(221/840), (37/140)⟩, ⟨(-13/16), (-3/4)⟩, strip221From48.certified 4 (by decide +kernel)⟩

def strip221Cell53 : CountRectangle :=
  ⟨53, 5, ⟨(221/840), (37/140)⟩, ⟨(-3/4), (-1/2)⟩, strip221From48.certified 5 (by decide +kernel)⟩

def strip221Cell54 : CountRectangle :=
  ⟨54, 5, ⟨(221/840), (37/140)⟩, ⟨(-1/2), 0⟩, strip221From48.certified 6 (by decide +kernel)⟩

def strip221Cell55 : CountRectangle :=
  ⟨55, 4, ⟨(221/840), (131958799152473/500000000000000)⟩, ⟨0, (1/8)⟩, strip221From48.certified 7 (by decide +kernel)⟩

def strip221Cell56 : CountRectangle :=
  ⟨56, 4, ⟨(221/840), (37/140)⟩, ⟨(1/8), (3/16)⟩, strip221From48.certified 8 (by decide +kernel)⟩

def strip221Cell57 : CountRectangle :=
  ⟨57, 4, ⟨(221/840), (443/1680)⟩, ⟨(3/16), (1/4)⟩, strip221From48.certified 9 (by decide +kernel)⟩

def strip221Cell58 : CountRectangle :=
  ⟨58, 4, ⟨(443/1680), (37/140)⟩, ⟨(3/16), (1/4)⟩, strip221From48.certified 10 (by decide +kernel)⟩

def strip221Cell59 : CountRectangle :=
  ⟨59, 5, ⟨(221/840), (37/140)⟩, ⟨(-3/4), (-1/2)⟩, strip221From48.certified 11 (by decide +kernel)⟩

def strip221Cell60 : CountRectangle :=
  ⟨60, 5, ⟨(221/840), (37/140)⟩, ⟨(-1/2), 0⟩, strip221From48.certified 12 (by decide +kernel)⟩

def strip221Box0 : CountCover :=
  ⟨⟨⟨(221/840), (37/140)⟩, ⟨(-21753/12500), (-80761/100000)⟩, (4737/20000), (85797/100000), (29383/50000), (43721/50000), (4737/20000), (7313/50000), (13732306614314852494011278765843583262510711408949/10185475150727994744769861042361656030037500000000), ⟨(880627353/2000000000), (4585071161/10000000000)⟩, ⟨(-99739052965233/125000000000000), (-71120345655633/200000000000000)⟩⟩,
   [⟨⟨(221/840), (59/224)⟩, [strip221Cell0, strip221Cell2, strip221Cell4, strip221Cell8, strip221Cell9, strip221Cell10]⟩,
    ⟨⟨(59/224), (443/1680)⟩, [strip221Cell0, strip221Cell3, strip221Cell4, strip221Cell8, strip221Cell9, strip221Cell10]⟩,
    ⟨⟨(443/1680), (887/3360)⟩, [strip221Cell1, strip221Cell5, strip221Cell7, strip221Cell8, strip221Cell9, strip221Cell10]⟩,
    ⟨⟨(887/3360), (37/140)⟩, [strip221Cell1, strip221Cell6, strip221Cell7, strip221Cell8, strip221Cell9, strip221Cell10]⟩]⟩

theorem strip221Box0_checked : strip221Box0.check 15 = true := by decide +kernel

def strip221Box1 : CountCover :=
  ⟨⟨⟨(221/840), (37/140)⟩, ⟨(-86241/50000), (-80761/100000)⟩, (5801/25000), (10791/12500), (7003/12500), (10469/12500), (5801/25000), (6767/50000), (1017216615804577164082652087069890583711053279409/757481903482891953609610888987394706050000000000), ⟨(880627353/2000000000), (4581572971/10000000000)⟩, ⟨(-395119434592011/500000000000000), (-71120345655633/200000000000000)⟩⟩,
   [⟨⟨(221/840), (59/224)⟩, [strip221Cell11, strip221Cell12, strip221Cell14, strip221Cell17, strip221Cell18]⟩,
    ⟨⟨(59/224), (443/1680)⟩, [strip221Cell11, strip221Cell13, strip221Cell14, strip221Cell17, strip221Cell18]⟩,
    ⟨⟨(443/1680), (37/140)⟩, [strip221Cell11, strip221Cell15, strip221Cell16, strip221Cell17, strip221Cell18]⟩]⟩

theorem strip221Box1_checked : strip221Box1.check 15 = true := by decide +kernel

def strip221Box2 : CountCover :=
  ⟨⟨⟨(221/840), (37/140)⟩, ⟨(-40381/50000), (7551/20000)⟩, (4737/20000), (85797/100000), (57651/100000), (41957/50000), (4737/20000), (3633/25000), (13732306614314852494011278765843583262510711408949/10185475150727994744769861042361656030037500000000), ⟨(880627353/2000000000), (4585071161/10000000000)⟩, ⟨(-185149758552341/500000000000000), (34621872336711/200000000000000)⟩⟩,
   [⟨⟨(221/840), (263459375887763/1000000000000000)⟩, [strip221Cell19, strip221Cell20, strip221Cell21, strip221Cell22, strip221Cell23]⟩,
    ⟨⟨(263459375887763/1000000000000000), (37/140)⟩, [strip221Cell19, strip221Cell20, strip221Cell21, strip221Cell22, strip221Cell23, strip221Cell24]⟩]⟩

theorem strip221Box2_checked : strip221Box2.check 15 = true := by decide +kernel

def strip221Box3 : CountCover :=
  ⟨⟨⟨(221/840), (37/140)⟩, ⟨(-40381/50000), (7551/20000)⟩, (6397/25000), (16937/20000), (56099/100000), (81391/100000), (6397/25000), (15023/100000), (15067994166438274471677473262575189773691465428301/11257550316174297534169969001562272580150000000000), ⟨(880627353/2000000000), (2299442553/5000000000)⟩, ⟨(-92853789732693/250000000000000), (17363090717703/100000000000000)⟩⟩,
   [⟨⟨(221/840), (1769/6720)⟩, [strip221Cell25, strip221Cell26, strip221Cell28, strip221Cell29, strip221Cell34, strip221Cell44, strip221Cell46, strip221Cell47, strip221Cell48]⟩,
    ⟨⟨(1769/6720), (59/224)⟩, [strip221Cell25, strip221Cell26, strip221Cell28, strip221Cell30, strip221Cell34, strip221Cell44, strip221Cell46, strip221Cell47, strip221Cell48]⟩,
    ⟨⟨(59/224), (131712303094099/500000000000000)⟩, [strip221Cell25, strip221Cell26, strip221Cell31, strip221Cell32, strip221Cell35, strip221Cell44, strip221Cell46, strip221Cell47, strip221Cell48]⟩,
    ⟨⟨(131712303094099/500000000000000), (253/960)⟩, [strip221Cell25, strip221Cell26, strip221Cell31, strip221Cell32, strip221Cell35, strip221Cell44, strip221Cell46, strip221Cell47, strip221Cell48, strip221Cell49]⟩,
    ⟨⟨(253/960), (443/1680)⟩, [strip221Cell25, strip221Cell26, strip221Cell31, strip221Cell33, strip221Cell35, strip221Cell44, strip221Cell46, strip221Cell47, strip221Cell48, strip221Cell49]⟩,
    ⟨⟨(443/1680), (591/2240)⟩, [strip221Cell25, strip221Cell27, strip221Cell36, strip221Cell37, strip221Cell42, strip221Cell45, strip221Cell46, strip221Cell47, strip221Cell48, strip221Cell49]⟩,
    ⟨⟨(591/2240), (887/3360)⟩, [strip221Cell25, strip221Cell27, strip221Cell36, strip221Cell38, strip221Cell42, strip221Cell45, strip221Cell46, strip221Cell47, strip221Cell48, strip221Cell49]⟩,
    ⟨⟨(887/3360), (355/1344)⟩, [strip221Cell25, strip221Cell27, strip221Cell39, strip221Cell40, strip221Cell43, strip221Cell45, strip221Cell46, strip221Cell47, strip221Cell48, strip221Cell49]⟩,
    ⟨⟨(355/1344), (37/140)⟩, [strip221Cell25, strip221Cell27, strip221Cell39, strip221Cell41, strip221Cell43, strip221Cell45, strip221Cell46, strip221Cell47, strip221Cell48, strip221Cell49]⟩]⟩

theorem strip221Box3_checked : strip221Box3.check 15 = true := by decide +kernel

def strip221Box4 : CountCover :=
  ⟨⟨⟨(221/840), (37/140)⟩, ⟨(18877/50000), (15627/10000)⟩, (4737/20000), (85797/100000), (58519/100000), (86693/100000), (4737/20000), (3653/25000), (13732306614314852494011278765843583262510711408949/10185475150727994744769861042361656030037500000000), ⟨(880627353/2000000000), (4585071161/10000000000)⟩, ⟨(16623602542581/100000000000000), (71650907032947/100000000000000)⟩⟩,
   [⟨⟨(221/840), (131958799152473/500000000000000)⟩, [strip221Cell50, strip221Cell51, strip221Cell52, strip221Cell53, strip221Cell54]⟩,
    ⟨⟨(131958799152473/500000000000000), (37/140)⟩, [strip221Cell51, strip221Cell52, strip221Cell53, strip221Cell54]⟩]⟩

theorem strip221Box4_checked : strip221Box4.check 15 = true := by decide +kernel

def strip221Box5 : CountCover :=
  ⟨⟨⟨(221/840), (37/140)⟩, ⟨(18877/50000), (15627/10000)⟩, (6397/25000), (16937/20000), (56891/100000), (83901/100000), (6397/25000), (15101/100000), (15067994166438274471677473262575189773691465428301/11257550316174297534169969001562272580150000000000), ⟨(880627353/2000000000), (2299442553/5000000000)⟩, ⟨(16623602542581/100000000000000), (35933388775731/50000000000000)⟩⟩,
   [⟨⟨(221/840), (443/1680)⟩, [strip221Cell55, strip221Cell56, strip221Cell57, strip221Cell59, strip221Cell60]⟩,
    ⟨⟨(443/1680), (131958799152473/500000000000000)⟩, [strip221Cell55, strip221Cell56, strip221Cell58, strip221Cell59, strip221Cell60]⟩,
    ⟨⟨(131958799152473/500000000000000), (37/140)⟩, [strip221Cell56, strip221Cell58, strip221Cell59, strip221Cell60]⟩]⟩

theorem strip221Box5_checked : strip221Box5.check 15 = true := by decide +kernel

def strip221Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip221Box0, strip221Box0_checked⟩,
   ⟨strip221Box1, strip221Box1_checked⟩,
   ⟨strip221Box2, strip221Box2_checked⟩,
   ⟨strip221Box3, strip221Box3_checked⟩,
   ⟨strip221Box4, strip221Box4_checked⟩,
   ⟨strip221Box5, strip221Box5_checked⟩]

end Sharp.Step15.CountPlacement
