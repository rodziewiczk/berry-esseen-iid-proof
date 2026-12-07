module

public import Step15.Cover.Strip266

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip266Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(19/60), (89/280)⟩, ⟨(-1/2), 0⟩, strip266From0.certified 0 (by decide +kernel)⟩

def strip266Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(19/60), (89/280)⟩, ⟨0, (1/16)⟩, strip266From0.certified 1 (by decide +kernel)⟩

def strip266Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(19/60), (533/1680)⟩, ⟨(1/16), (1/8)⟩, strip266From0.certified 2 (by decide +kernel)⟩

def strip266Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(533/1680), (89/280)⟩, ⟨(1/16), (1/8)⟩, strip266From0.certified 3 (by decide +kernel)⟩

def strip266Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(19/60), (533/1680)⟩, ⟨(1/8), (3/16)⟩, strip266From0.certified 4 (by decide +kernel)⟩

def strip266Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(533/1680), (89/280)⟩, ⟨(1/8), (3/16)⟩, strip266From0.certified 5 (by decide +kernel)⟩

def strip266Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(19/60), (89/280)⟩, ⟨(-13/16), (-3/4)⟩, strip266From0.certified 6 (by decide +kernel)⟩

def strip266Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(19/60), (89/280)⟩, ⟨(-3/4), (-1/2)⟩, strip266From0.certified 7 (by decide +kernel)⟩

def strip266Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(19/60), (89/280)⟩, ⟨(-1/2), 0⟩, strip266From0.certified 8 (by decide +kernel)⟩

def strip266Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(19/60), (89/280)⟩, ⟨0, (1/16)⟩, strip266From0.certified 9 (by decide +kernel)⟩

def strip266Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(19/60), (533/1680)⟩, ⟨(1/16), (1/8)⟩, strip266From0.certified 10 (by decide +kernel)⟩

def strip266Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(533/1680), (89/280)⟩, ⟨(1/16), (1/8)⟩, strip266From0.certified 11 (by decide +kernel)⟩

def strip266Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(19/60), (533/1680)⟩, ⟨(1/8), (5/32)⟩, strip266From0.certified 12 (by decide +kernel)⟩

def strip266Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(19/60), (71/224)⟩, ⟨(5/32), (3/16)⟩, strip266From0.certified 13 (by decide +kernel)⟩

def strip266Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(71/224), (533/1680)⟩, ⟨(5/32), (3/16)⟩, strip266From0.certified 14 (by decide +kernel)⟩

def strip266Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(533/1680), (89/280)⟩, ⟨(1/8), (5/32)⟩, strip266From0.certified 15 (by decide +kernel)⟩

def strip266Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(533/1680), (1067/3360)⟩, ⟨(5/32), (3/16)⟩, strip266From16.certified 0 (by decide +kernel)⟩

def strip266Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(1067/3360), (89/280)⟩, ⟨(5/32), (3/16)⟩, strip266From16.certified 1 (by decide +kernel)⟩

def strip266Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(19/60), (533/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip266From16.certified 2 (by decide +kernel)⟩

def strip266Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(533/1680), (89/280)⟩, ⟨(-13/16), (-3/4)⟩, strip266From16.certified 3 (by decide +kernel)⟩

def strip266Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(19/60), (89/280)⟩, ⟨(-3/4), (-1/2)⟩, strip266From16.certified 4 (by decide +kernel)⟩

def strip266Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(19/60), (296877366650623/937500000000000)⟩, ⟨(-11/16), (-5/8)⟩, strip266From16.certified 5 (by decide +kernel)⟩

def strip266Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(19/60), (89/280)⟩, ⟨(-5/8), (-1/2)⟩, strip266From16.certified 6 (by decide +kernel)⟩

def strip266Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(19/60), (89/280)⟩, ⟨(-1/2), (-3/8)⟩, strip266From16.certified 7 (by decide +kernel)⟩

def strip266Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(19/60), (89/280)⟩, ⟨(-3/8), (-5/16)⟩, strip266From16.certified 8 (by decide +kernel)⟩

def strip266Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(19/60), (533/1680)⟩, ⟨(-5/16), (-1/4)⟩, strip266From16.certified 9 (by decide +kernel)⟩

def strip266Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(533/1680), (89/280)⟩, ⟨(-5/16), (-1/4)⟩, strip266From16.certified 10 (by decide +kernel)⟩

def strip266Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(19/60), (89/280)⟩, ⟨(-1/4), 0⟩, strip266From16.certified 11 (by decide +kernel)⟩

def strip266Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(19/60), (89/280)⟩, ⟨(-1/4), 0⟩, strip266From16.certified 12 (by decide +kernel)⟩

def strip266Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(19/60), (89/280)⟩, ⟨0, (1/4)⟩, strip266From16.certified 13 (by decide +kernel)⟩

def strip266Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(19/60), (89/280)⟩, ⟨(1/4), (1/2)⟩, strip266From16.certified 14 (by decide +kernel)⟩

def strip266Box0 : CountCover :=
  ⟨⟨⟨(19/60), (89/280)⟩, ⟨(-163763/100000), (-3111/4000)⟩, (4061/25000), (44797/50000), (11353/25000), (8761/12500), (4061/25000), (3057/25000), (1702789054383/1400000000000), ⟨(581470239/1250000000), (4771302893/10000000000)⟩, ⟨(-781362875666359/1000000000000000), (-1808953913529/5000000000000)⟩⟩,
   [⟨⟨(19/60), (533/1680)⟩, [strip266Cell0, strip266Cell1, strip266Cell2, strip266Cell4, strip266Cell6, strip266Cell7]⟩,
    ⟨⟨(533/1680), (89/280)⟩, [strip266Cell0, strip266Cell1, strip266Cell3, strip266Cell5, strip266Cell6, strip266Cell7]⟩]⟩

theorem strip266Box0_checked : strip266Box0.check 15 = true := by decide +kernel

def strip266Box1 : CountCover :=
  ⟨⟨⟨(19/60), (89/280)⟩, ⟨(-82019/50000), (-3111/4000)⟩, (9077/50000), (22103/25000), (23493/50000), (14309/20000), (9077/50000), (2621/20000), (445409463118539668180133912258617571423294492690098177183850097/367359760700571689788848288925538566411494844394267600000000000), ⟨(581470239/1250000000), (4784627951/10000000000)⟩, ⟨(-392430399913069/500000000000000), (-1808953913529/5000000000000)⟩⟩,
   [⟨⟨(19/60), (71/224)⟩, [strip266Cell8, strip266Cell9, strip266Cell10, strip266Cell12, strip266Cell13, strip266Cell18, strip266Cell20]⟩,
    ⟨⟨(71/224), (533/1680)⟩, [strip266Cell8, strip266Cell9, strip266Cell10, strip266Cell12, strip266Cell14, strip266Cell18, strip266Cell20]⟩,
    ⟨⟨(533/1680), (1067/3360)⟩, [strip266Cell8, strip266Cell9, strip266Cell11, strip266Cell15, strip266Cell16, strip266Cell19, strip266Cell20]⟩,
    ⟨⟨(1067/3360), (89/280)⟩, [strip266Cell8, strip266Cell9, strip266Cell11, strip266Cell15, strip266Cell17, strip266Cell19, strip266Cell20]⟩]⟩

theorem strip266Box1_checked : strip266Box1.check 15 = true := by decide +kernel

def strip266Box2 : CountCover :=
  ⟨⟨⟨(19/60), (89/280)⟩, ⟨(-4861/6250), (7949/20000)⟩, (23543/100000), (84863/100000), (25753/50000), (37981/50000), (23543/100000), (17141/100000), (983125235536059179115266600078984702822206481000232650961722281848675597/812702856147340073527539273811219685022951614279966308075237600000000000), ⟨(581470239/1250000000), (4822025643/10000000000)⟩, ⟨(-23439866650623/62500000000000), (38330281836207/200000000000000)⟩⟩,
   [⟨⟨(19/60), (296877366650623/937500000000000)⟩, [strip266Cell21, strip266Cell22, strip266Cell23, strip266Cell24, strip266Cell25, strip266Cell27]⟩,
    ⟨⟨(296877366650623/937500000000000), (533/1680)⟩, [strip266Cell22, strip266Cell23, strip266Cell24, strip266Cell25, strip266Cell27]⟩,
    ⟨⟨(533/1680), (89/280)⟩, [strip266Cell22, strip266Cell23, strip266Cell24, strip266Cell26, strip266Cell27]⟩]⟩

theorem strip266Box2_checked : strip266Box2.check 15 = true := by decide +kernel

def strip266Box3 : CountCover :=
  ⟨⟨⟨(19/60), (89/280)⟩, ⟨(1242/3125), (3047/2000)⟩, (18893/100000), (10991/12500), (23897/50000), (72317/100000), (18893/100000), (13617/100000), (49735097189435706000442595333775406804873033378256894808692297/41053019098866028244088986439985218734666496094747600000000000), ⟨(581470239/1250000000), (299360851/625000000)⟩, ⟨(361093018419/1953125000000), (912152512997/1250000000000)⟩⟩,
   [⟨⟨(19/60), (89/280)⟩, [strip266Cell28, strip266Cell29, strip266Cell30]⟩]⟩

theorem strip266Box3_checked : strip266Box3.check 15 = true := by decide +kernel

def strip266Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip266Box0, strip266Box0_checked⟩,
   ⟨strip266Box1, strip266Box1_checked⟩,
   ⟨strip266Box2, strip266Box2_checked⟩,
   ⟨strip266Box3, strip266Box3_checked⟩]

end Sharp.Step15.CountPlacement
