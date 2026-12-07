module

public import Step15.Cover.Strip258

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip258Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(43/140), (37/120)⟩, ⟨(-1/2), 0⟩, strip258From0.certified 0 (by decide +kernel)⟩

def strip258Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(43/140), (37/120)⟩, ⟨0, (1/16)⟩, strip258From0.certified 1 (by decide +kernel)⟩

def strip258Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(43/140), (517/1680)⟩, ⟨(1/16), (1/8)⟩, strip258From0.certified 2 (by decide +kernel)⟩

def strip258Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(517/1680), (37/120)⟩, ⟨(1/16), (1/8)⟩, strip258From0.certified 3 (by decide +kernel)⟩

def strip258Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(43/140), (517/1680)⟩, ⟨(1/8), (3/16)⟩, strip258From0.certified 4 (by decide +kernel)⟩

def strip258Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(517/1680), (37/120)⟩, ⟨(1/8), (3/16)⟩, strip258From0.certified 5 (by decide +kernel)⟩

def strip258Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(43/140), (517/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip258From0.certified 6 (by decide +kernel)⟩

def strip258Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(517/1680), (37/120)⟩, ⟨(-13/16), (-3/4)⟩, strip258From0.certified 7 (by decide +kernel)⟩

def strip258Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(184351327336067/600000000000000), (37/120)⟩, ⟨(-3/4), (-1/2)⟩, strip258From0.certified 8 (by decide +kernel)⟩

def strip258Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(43/140), (37/120)⟩, ⟨(-1/2), 0⟩, strip258From0.certified 9 (by decide +kernel)⟩

def strip258Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(43/140), (37/120)⟩, ⟨0, (1/16)⟩, strip258From0.certified 10 (by decide +kernel)⟩

def strip258Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(43/140), (517/1680)⟩, ⟨(1/16), (1/8)⟩, strip258From0.certified 11 (by decide +kernel)⟩

def strip258Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(517/1680), (37/120)⟩, ⟨(1/16), (1/8)⟩, strip258From0.certified 12 (by decide +kernel)⟩

def strip258Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(43/140), (517/1680)⟩, ⟨(1/8), (3/16)⟩, strip258From0.certified 13 (by decide +kernel)⟩

def strip258Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(517/1680), (37/120)⟩, ⟨(1/8), (3/16)⟩, strip258From0.certified 14 (by decide +kernel)⟩

def strip258Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(43/140), (37/120)⟩, ⟨(-13/16), (-3/4)⟩, strip258From0.certified 15 (by decide +kernel)⟩

def strip258Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(184351327336067/600000000000000), (37/120)⟩, ⟨(-3/4), (-1/2)⟩, strip258From16.certified 0 (by decide +kernel)⟩

def strip258Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(43/140), (37/120)⟩, ⟨(-1/2), 0⟩, strip258From16.certified 1 (by decide +kernel)⟩

def strip258Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(43/140), (37/120)⟩, ⟨0, (1/8)⟩, strip258From16.certified 2 (by decide +kernel)⟩

def strip258Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(43/140), (37/120)⟩, ⟨(-7/8), (-3/4)⟩, strip258From16.certified 3 (by decide +kernel)⟩

def strip258Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(184351327336067/600000000000000), (37/120)⟩, ⟨(1/4), (1/2)⟩, strip258From16.certified 4 (by decide +kernel)⟩

def strip258Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(43/140), (67287656708861/218750000000000)⟩, ⟨(-49/64), (-3/4)⟩, strip258From16.certified 5 (by decide +kernel)⟩

def strip258Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(67287656708861/218750000000000), (4813415244123/15625000000000)⟩, ⟨(-49/64), (-3/4)⟩, strip258From16.certified 6 (by decide +kernel)⟩

def strip258Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(43/140), (37/120)⟩, ⟨(-3/4), (-11/16)⟩, strip258From16.certified 7 (by decide +kernel)⟩

def strip258Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(43/140), (37/120)⟩, ⟨(-11/16), (-5/8)⟩, strip258From16.certified 8 (by decide +kernel)⟩

def strip258Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(43/140), (37/120)⟩, ⟨(-5/8), (-1/2)⟩, strip258From16.certified 9 (by decide +kernel)⟩

def strip258Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(43/140), (37/120)⟩, ⟨(-1/2), (-1/4)⟩, strip258From16.certified 10 (by decide +kernel)⟩

def strip258Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(43/140), (37/120)⟩, ⟨(-1/4), 0⟩, strip258From16.certified 11 (by decide +kernel)⟩

def strip258Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(43/140), (288768766156289/937500000000000)⟩, ⟨(-25/32), (-3/4)⟩, strip258From16.certified 12 (by decide +kernel)⟩

def strip258Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(43/140), (37/120)⟩, ⟨(-3/4), (-1/2)⟩, strip258From16.certified 13 (by decide +kernel)⟩

def strip258Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(43/140), (37/120)⟩, ⟨(-1/2), (-1/4)⟩, strip258From16.certified 14 (by decide +kernel)⟩

def strip258Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(43/140), (37/120)⟩, ⟨(-1/4), 0⟩, strip258From16.certified 15 (by decide +kernel)⟩

def strip258Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(43/140), (288859760780531/937500000000000)⟩, ⟨(-13/16), (-3/4)⟩, strip258From32.certified 0 (by decide +kernel)⟩

def strip258Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(43/140), (37/120)⟩, ⟨(-3/4), (-1/2)⟩, strip258From32.certified 1 (by decide +kernel)⟩

def strip258Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(43/140), (37/120)⟩, ⟨(-1/2), 0⟩, strip258From32.certified 2 (by decide +kernel)⟩

def strip258Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(43/140), (1033/3360)⟩, ⟨(-7/32), (-3/16)⟩, strip258From32.certified 3 (by decide +kernel)⟩

def strip258Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(1033/3360), (517/1680)⟩, ⟨(-7/32), (-3/16)⟩, strip258From32.certified 4 (by decide +kernel)⟩

def strip258Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(517/1680), (69/224)⟩, ⟨(-7/32), (-3/16)⟩, strip258From32.certified 5 (by decide +kernel)⟩

def strip258Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(69/224), (37/120)⟩, ⟨(-7/32), (-3/16)⟩, strip258From32.certified 6 (by decide +kernel)⟩

def strip258Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(43/140), (517/1680)⟩, ⟨(-3/16), (-1/8)⟩, strip258From32.certified 7 (by decide +kernel)⟩

def strip258Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(517/1680), (37/120)⟩, ⟨(-3/16), (-1/8)⟩, strip258From32.certified 8 (by decide +kernel)⟩

def strip258Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(43/140), (37/120)⟩, ⟨(-1/8), 0⟩, strip258From32.certified 9 (by decide +kernel)⟩

def strip258Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(43/140), (37/120)⟩, ⟨0, (1/4)⟩, strip258From32.certified 10 (by decide +kernel)⟩

def strip258Cell43 : CountRectangle :=
  ⟨43, 6, ⟨(43/140), (37/120)⟩, ⟨(-3/4), (-1/2)⟩, strip258From32.certified 11 (by decide +kernel)⟩

def strip258Box0 : CountCover :=
  ⟨⟨⟨(43/140), (37/120)⟩, ⟨(-82479/50000), (-3111/4000)⟩, (2201/12500), (44447/50000), (47641/100000), (36623/50000), (2201/12500), (2559/20000), (34085591073625412650569248775276752603934476639360597994589/27511907456789184576691216420447111836502468132110000000000), ⟨(4613091397/10000000000), (4743443429/10000000000)⟩, ⟨(-391234470580491/500000000000000), (-14351327336067/40000000000000)⟩⟩,
   [⟨⟨(43/140), (184351327336067/600000000000000)⟩, [strip258Cell0, strip258Cell1, strip258Cell2, strip258Cell4, strip258Cell6]⟩,
    ⟨⟨(184351327336067/600000000000000), (517/1680)⟩, [strip258Cell0, strip258Cell1, strip258Cell2, strip258Cell4, strip258Cell6, strip258Cell8]⟩,
    ⟨⟨(517/1680), (37/120)⟩, [strip258Cell0, strip258Cell1, strip258Cell3, strip258Cell5, strip258Cell7, strip258Cell8]⟩]⟩

theorem strip258Box0_checked : strip258Box0.check 15 = true := by decide +kernel

def strip258Box1 : CountCover :=
  ⟨⟨⟨(43/140), (37/120)⟩, ⟨(-31999/20000), (-3111/4000)⟩, (3397/20000), (143/160), (46087/100000), (71181/100000), (3397/20000), (5889/50000), (2375582146438892389203006276413594165820556795627408349295691/1923818904411942750288171291245098182999918728245440000000000), ⟨(4613091397/10000000000), (2369531717/5000000000)⟩, ⟨(-75822645412283/100000000000000), (-14351327336067/40000000000000)⟩⟩,
   [⟨⟨(43/140), (184351327336067/600000000000000)⟩, [strip258Cell9, strip258Cell10, strip258Cell11, strip258Cell13, strip258Cell15]⟩,
    ⟨⟨(184351327336067/600000000000000), (517/1680)⟩, [strip258Cell9, strip258Cell10, strip258Cell11, strip258Cell13, strip258Cell15, strip258Cell16]⟩,
    ⟨⟨(517/1680), (37/120)⟩, [strip258Cell9, strip258Cell10, strip258Cell12, strip258Cell14, strip258Cell15, strip258Cell16]⟩]⟩

theorem strip258Box1_checked : strip258Box1.check 15 = true := by decide +kernel

def strip258Box2 : CountCover :=
  ⟨⟨⟨(43/140), (37/120)⟩, ⟨(-41381/25000), (-3111/4000)⟩, (3327/20000), (22387/25000), (46453/100000), (71861/100000), (3327/20000), (11921/100000), (12961/9600), ⟨(4613091397/10000000000), (947320197/2000000000)⟩, ⟨(-39201057072057/50000000000000), (-14351327336067/40000000000000)⟩⟩,
   [⟨⟨(43/140), (184351327336067/600000000000000)⟩, [strip258Cell17, strip258Cell18, strip258Cell19]⟩,
    ⟨⟨(184351327336067/600000000000000), (37/120)⟩, [strip258Cell17, strip258Cell18, strip258Cell19, strip258Cell20]⟩]⟩

theorem strip258Box2_checked : strip258Box2.check 15 = true := by decide +kernel

def strip258Box3 : CountCover :=
  ⟨⟨⟨(43/140), (37/120)⟩, ⟨(-4861/6250), (7949/20000)⟩, (2119/10000), (86437/100000), (50743/100000), (3033/4000), (2119/10000), (15673/100000), (141500722448042530157116219919285283756812167426724998978669/114300703221267323715074409739592427099765021204660000000000), ⟨(4613091397/10000000000), (238427429/500000000)⟩, ⟨(-1158995732369/3125000000000), (1895259633121/10000000000000)⟩⟩,
   [⟨⟨(43/140), (67287656708861/218750000000000)⟩, [strip258Cell21, strip258Cell23, strip258Cell24, strip258Cell25, strip258Cell26, strip258Cell27]⟩,
    ⟨⟨(67287656708861/218750000000000), (4813415244123/15625000000000)⟩, [strip258Cell22, strip258Cell23, strip258Cell24, strip258Cell25, strip258Cell26, strip258Cell27]⟩,
    ⟨⟨(4813415244123/15625000000000), (37/120)⟩, [strip258Cell23, strip258Cell24, strip258Cell25, strip258Cell26, strip258Cell27]⟩]⟩

theorem strip258Box3_checked : strip258Box3.check 15 = true := by decide +kernel

def strip258Box4 : CountCover :=
  ⟨⟨⟨(43/140), (37/120)⟩, ⟨(-4861/6250), (7949/20000)⟩, (20127/100000), (1091/1250), (1167/2500), (70651/100000), (20127/100000), (2799/20000), (23171491987970191082287945091963896911718629264667791848643520276359/18796171022860475389472773800012776773980159991944446452960000000000), ⟨(4613091397/10000000000), (4761112149/10000000000)⟩, ⟨(-23143766156289/62500000000000), (37846080472401/200000000000000)⟩⟩,
   [⟨⟨(43/140), (288768766156289/937500000000000)⟩, [strip258Cell28, strip258Cell29, strip258Cell30, strip258Cell31]⟩,
    ⟨⟨(288768766156289/937500000000000), (37/120)⟩, [strip258Cell29, strip258Cell30, strip258Cell31]⟩]⟩

theorem strip258Box4_checked : strip258Box4.check 15 = true := by decide +kernel

def strip258Box5 : CountCover :=
  ⟨⟨⟨(43/140), (37/120)⟩, ⟨(-4861/6250), (7949/20000)⟩, (11403/50000), (683/800), (12987/25000), (76953/100000), (11403/50000), (102/625), (12961/9600), ⟨(4613091397/10000000000), (4779831471/10000000000)⟩, ⟨(-23234760780531/62500000000000), (37994880362979/200000000000000)⟩⟩,
   [⟨⟨(43/140), (288859760780531/937500000000000)⟩, [strip258Cell32, strip258Cell33, strip258Cell34]⟩,
    ⟨⟨(288859760780531/937500000000000), (37/120)⟩, [strip258Cell33, strip258Cell34]⟩]⟩

theorem strip258Box5_checked : strip258Box5.check 15 = true := by decide +kernel

def strip258Box6 : CountCover :=
  ⟨⟨⟨(43/140), (37/120)⟩, ⟨(1242/3125), (31453/20000)⟩, (162/625), (41737/50000), (27989/50000), (20611/25000), (162/625), (1151/6250), (1624242290729600416039923485175413253801642622388505736738688294578763/1322912600845807736514598512329219574991013019674784046663320000000000), ⟨(4613091397/10000000000), (4801498609/10000000000)⟩, ⟨(2864729757537/15625000000000), (151021535748877/200000000000000)⟩⟩,
   [⟨⟨(43/140), (1033/3360)⟩, [strip258Cell35, strip258Cell39, strip258Cell41, strip258Cell42, strip258Cell43]⟩,
    ⟨⟨(1033/3360), (517/1680)⟩, [strip258Cell36, strip258Cell39, strip258Cell41, strip258Cell42, strip258Cell43]⟩,
    ⟨⟨(517/1680), (69/224)⟩, [strip258Cell37, strip258Cell40, strip258Cell41, strip258Cell42, strip258Cell43]⟩,
    ⟨⟨(69/224), (37/120)⟩, [strip258Cell38, strip258Cell40, strip258Cell41, strip258Cell42, strip258Cell43]⟩]⟩

theorem strip258Box6_checked : strip258Box6.check 15 = true := by decide +kernel

def strip258Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip258Box0, strip258Box0_checked⟩,
   ⟨strip258Box1, strip258Box1_checked⟩,
   ⟨strip258Box2, strip258Box2_checked⟩,
   ⟨strip258Box3, strip258Box3_checked⟩,
   ⟨strip258Box4, strip258Box4_checked⟩,
   ⟨strip258Box5, strip258Box5_checked⟩,
   ⟨strip258Box6, strip258Box6_checked⟩]

end Sharp.Step15.CountPlacement
