module

public import Step16.Cover.Strip238

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip238Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(17/60), (239/840)⟩, ⟨(-1/2), 0⟩, strip238From0.certified 0 (by decide +kernel)⟩

def strip238Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(17/60), (239/840)⟩, ⟨0, (1/8)⟩, strip238From0.certified 1 (by decide +kernel)⟩

def strip238Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(17/60), (239/840)⟩, ⟨(1/8), (3/16)⟩, strip238From0.certified 2 (by decide +kernel)⟩

def strip238Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(4549403919655243/16000000000000000), (239/840)⟩, ⟨(3/16), (1/4)⟩, strip238From0.certified 3 (by decide +kernel)⟩

def strip238Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(17/60), (239/840)⟩, ⟨(-1/2), 0⟩, strip238From0.certified 4 (by decide +kernel)⟩

def strip238Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(17/60), (239/840)⟩, ⟨0, (1/8)⟩, strip238From0.certified 5 (by decide +kernel)⟩

def strip238Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(17/60), (159/560)⟩, ⟨(1/8), (3/16)⟩, strip238From0.certified 6 (by decide +kernel)⟩

def strip238Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(159/560), (239/840)⟩, ⟨(1/8), (3/16)⟩, strip238From0.certified 7 (by decide +kernel)⟩

def strip238Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(4549403919655243/16000000000000000), (239/840)⟩, ⟨(-13/16), (-3/4)⟩, strip238From0.certified 8 (by decide +kernel)⟩

def strip238Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(17/60), (239/840)⟩, ⟨0, (1/4)⟩, strip238From0.certified 9 (by decide +kernel)⟩

def strip238Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(17/60), (239/840)⟩, ⟨(1/4), (1/2)⟩, strip238From0.certified 10 (by decide +kernel)⟩

def strip238Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(17/60), (239/840)⟩, ⟨(-1/2), 0⟩, strip238From0.certified 11 (by decide +kernel)⟩

def strip238Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(17/60), (159/560)⟩, ⟨(1/8), (3/16)⟩, strip238From0.certified 12 (by decide +kernel)⟩

def strip238Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(159/560), (191/672)⟩, ⟨(5/32), (3/16)⟩, strip238From0.certified 13 (by decide +kernel)⟩

def strip238Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(191/672), (239/840)⟩, ⟨(5/32), (3/16)⟩, strip238From0.certified 14 (by decide +kernel)⟩

def strip238Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(17/60), (159/560)⟩, ⟨(-13/16), (-25/32)⟩, strip238From0.certified 15 (by decide +kernel)⟩

def strip238Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(17/60), (159/560)⟩, ⟨(-25/32), (-3/4)⟩, strip238From16.certified 0 (by decide +kernel)⟩

def strip238Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(159/560), (239/840)⟩, ⟨(-13/16), (-25/32)⟩, strip238From16.certified 1 (by decide +kernel)⟩

def strip238Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(159/560), (239/840)⟩, ⟨(-25/32), (-3/4)⟩, strip238From16.certified 2 (by decide +kernel)⟩

def strip238Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(17/60), (239/840)⟩, ⟨(-3/4), (-1/2)⟩, strip238From16.certified 3 (by decide +kernel)⟩

def strip238Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(17/60), (239/840)⟩, ⟨(-1/2), 0⟩, strip238From16.certified 4 (by decide +kernel)⟩

def strip238Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(17/60), (159/560)⟩, ⟨(1/8), (3/16)⟩, strip238From16.certified 5 (by decide +kernel)⟩

def strip238Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(159/560), (239/840)⟩, ⟨(1/8), (3/16)⟩, strip238From16.certified 6 (by decide +kernel)⟩

def strip238Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(17/60), (159/560)⟩, ⟨(-13/16), (-3/4)⟩, strip238From16.certified 7 (by decide +kernel)⟩

def strip238Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(159/560), (239/840)⟩, ⟨(-13/16), (-3/4)⟩, strip238From16.certified 8 (by decide +kernel)⟩

def strip238Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(17/60), (239/840)⟩, ⟨(-3/4), (-1/2)⟩, strip238From16.certified 9 (by decide +kernel)⟩

def strip238Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(17/60), (239/840)⟩, ⟨(-1/2), 0⟩, strip238From16.certified 10 (by decide +kernel)⟩

def strip238Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(17/60), (4533943292242953/16000000000000000)⟩, ⟨(-3/8), (-5/16)⟩, strip238From16.certified 11 (by decide +kernel)⟩

def strip238Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(17/60), (239/840)⟩, ⟨(-5/16), (-1/4)⟩, strip238From16.certified 12 (by decide +kernel)⟩

def strip238Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(17/60), (239/840)⟩, ⟨(-1/4), 0⟩, strip238From16.certified 13 (by decide +kernel)⟩

def strip238Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(17/60), (239/840)⟩, ⟨0, (1/2)⟩, strip238From16.certified 14 (by decide +kernel)⟩

def strip238Box0 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(-84431/50000), (-80313/100000)⟩, (3333/20000), (90609/100000), (47403/100000), (74107/100000), (3333/20000), (5439/50000), (133512052026039423483829462788271881834573356242594200562324363/102581660452537846908239747134787457568258201228706400000000000), ⟨(4506168611/10000000000), (578232269/1250000000)⟩, ⟨(-48820728703939/62500000000000), (-361903919655243/1000000000000000)⟩⟩,
   [⟨⟨(17/60), (4549403919655243/16000000000000000)⟩, [strip238Cell0, strip238Cell1, strip238Cell2]⟩,
    ⟨⟨(4549403919655243/16000000000000000), (239/840)⟩, [strip238Cell0, strip238Cell1, strip238Cell2, strip238Cell3]⟩]⟩

theorem strip238Box0_checked : strip238Box0.check 16 = true := by decide +kernel

def strip238Box1 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(-42409/25000), (-80313/100000)⟩, (19089/100000), (2233/2500), (49371/100000), (75949/100000), (19089/100000), (5971/50000), (354331293494821996923825254700989604041859074976263560325231/273827966879981704294214244219707883901735907338362500000000), ⟨(4506168611/10000000000), (464220461/1000000000)⟩, ⟨(-19687125530549/25000000000000), (-361903919655243/1000000000000000)⟩⟩,
   [⟨⟨(17/60), (159/560)⟩, [strip238Cell4, strip238Cell5, strip238Cell6]⟩,
    ⟨⟨(159/560), (4549403919655243/16000000000000000)⟩, [strip238Cell4, strip238Cell5, strip238Cell7]⟩,
    ⟨⟨(4549403919655243/16000000000000000), (239/840)⟩, [strip238Cell4, strip238Cell5, strip238Cell7, strip238Cell8]⟩]⟩

theorem strip238Box1_checked : strip238Box1.check 16 = true := by decide +kernel

def strip238Box2 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(-40157/50000), (17039/50000)⟩, (14921/100000), (91539/100000), (21539/50000), (8517/12500), (14921/100000), (9597/100000), (1117436202981819872958314119081808341527998766344759642137642387/857648980810315388646464334841020523533524617101393600000000000), ⟨(4506168611/10000000000), (576757689/1250000000)⟩, ⟨(-23160858517173/62500000000000), (9827374262871/62500000000000)⟩⟩,
   [⟨⟨(17/60), (239/840)⟩, [strip238Cell9, strip238Cell10, strip238Cell11]⟩]⟩

theorem strip238Box2_checked : strip238Box2.check 16 = true := by decide +kernel

def strip238Box3 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(-40157/50000), (17039/50000)⟩, (9757/50000), (22229/25000), (49291/100000), (74107/100000), (9757/50000), (1589/12500), (526652981506339385245821791174628137683355868514328481998507/405625713685343499900189740022591196512691389686475000000000), ⟨(4506168611/10000000000), (1161266177/2500000000)⟩, ⟨(-46632965869789/125000000000000), (19786814389903/125000000000000)⟩⟩,
   [⟨⟨(17/60), (159/560)⟩, [strip238Cell12, strip238Cell15, strip238Cell16, strip238Cell19, strip238Cell20]⟩,
    ⟨⟨(159/560), (191/672)⟩, [strip238Cell13, strip238Cell17, strip238Cell18, strip238Cell19, strip238Cell20]⟩,
    ⟨⟨(191/672), (239/840)⟩, [strip238Cell14, strip238Cell17, strip238Cell18, strip238Cell19, strip238Cell20]⟩]⟩

theorem strip238Box3_checked : strip238Box3.check 16 = true := by decide +kernel

def strip238Box4 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(-40157/50000), (17039/50000)⟩, (19067/100000), (22341/25000), (41921/100000), (18147/25000), (19067/100000), (12031/100000), (42083/32000), ⟨(4506168611/10000000000), (464205651/1000000000)⟩, ⟨(-18641106327207/50000000000000), (7909600087389/50000000000000)⟩⟩,
   [⟨⟨(17/60), (159/560)⟩, [strip238Cell21, strip238Cell23, strip238Cell25, strip238Cell26]⟩,
    ⟨⟨(159/560), (239/840)⟩, [strip238Cell22, strip238Cell24, strip238Cell25, strip238Cell26]⟩]⟩

theorem strip238Box4_checked : strip238Box4.check 16 = true := by decide +kernel

def strip238Box5 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(34077/100000), (37117/25000)⟩, (5123/20000), (85177/100000), (14073/25000), (83081/100000), (5123/20000), (3333/20000), (288270455609369274758620284194212857586702295879051/224017828170322589037497621766965200466550000000000), ⟨(4506168611/10000000000), (2342964929/5000000000)⟩, ⟨(153556707757047/1000000000000000), (86963829269693/125000000000000)⟩⟩,
   [⟨⟨(17/60), (4533943292242953/16000000000000000)⟩, [strip238Cell27, strip238Cell28, strip238Cell29, strip238Cell30]⟩,
    ⟨⟨(4533943292242953/16000000000000000), (239/840)⟩, [strip238Cell28, strip238Cell29, strip238Cell30]⟩]⟩

theorem strip238Box5_checked : strip238Box5.check 16 = true := by decide +kernel

def strip238Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip238Box0, strip238Box0_checked⟩,
   ⟨strip238Box1, strip238Box1_checked⟩,
   ⟨strip238Box2, strip238Box2_checked⟩,
   ⟨strip238Box3, strip238Box3_checked⟩,
   ⟨strip238Box4, strip238Box4_checked⟩,
   ⟨strip238Box5, strip238Box5_checked⟩]

end Sharp.Step16.CountPlacement
