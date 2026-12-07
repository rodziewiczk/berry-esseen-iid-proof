module

public import Step16.Cover.Strip237

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip237Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(79/280), (17/60)⟩, ⟨(-1/2), 0⟩, strip237From0.certified 0 (by decide +kernel)⟩

def strip237Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(79/280), (17/60)⟩, ⟨0, (1/8)⟩, strip237From0.certified 1 (by decide +kernel)⟩

def strip237Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(79/280), (17/60)⟩, ⟨(1/8), (3/16)⟩, strip237From0.certified 2 (by decide +kernel)⟩

def strip237Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(79/280), (17/60)⟩, ⟨(-1/2), 0⟩, strip237From0.certified 3 (by decide +kernel)⟩

def strip237Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(79/280), (17/60)⟩, ⟨0, (1/8)⟩, strip237From0.certified 4 (by decide +kernel)⟩

def strip237Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(79/280), (95/336)⟩, ⟨(1/8), (3/16)⟩, strip237From0.certified 5 (by decide +kernel)⟩

def strip237Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(95/336), (17/60)⟩, ⟨(1/8), (3/16)⟩, strip237From0.certified 6 (by decide +kernel)⟩

def strip237Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(79/280), (17/60)⟩, ⟨0, (1/4)⟩, strip237From0.certified 7 (by decide +kernel)⟩

def strip237Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(79/280), (17/60)⟩, ⟨(1/4), (1/2)⟩, strip237From0.certified 8 (by decide +kernel)⟩

def strip237Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(79/280), (17/60)⟩, ⟨(-1/2), 0⟩, strip237From0.certified 9 (by decide +kernel)⟩

def strip237Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(79/280), (95/336)⟩, ⟨(1/8), (3/16)⟩, strip237From0.certified 10 (by decide +kernel)⟩

def strip237Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(95/336), (17/60)⟩, ⟨(1/8), (3/16)⟩, strip237From0.certified 11 (by decide +kernel)⟩

def strip237Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(79/280), (95/336)⟩, ⟨(-13/16), (-3/4)⟩, strip237From0.certified 12 (by decide +kernel)⟩

def strip237Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(95/336), (17/60)⟩, ⟨(-13/16), (-3/4)⟩, strip237From0.certified 13 (by decide +kernel)⟩

def strip237Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(79/280), (17/60)⟩, ⟨(-3/4), (-1/2)⟩, strip237From0.certified 14 (by decide +kernel)⟩

def strip237Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(79/280), (17/60)⟩, ⟨(-1/2), 0⟩, strip237From0.certified 15 (by decide +kernel)⟩

def strip237Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(79/280), (17/60)⟩, ⟨(1/8), (3/16)⟩, strip237From16.certified 0 (by decide +kernel)⟩

def strip237Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(79/280), (95/336)⟩, ⟨(-13/16), (-3/4)⟩, strip237From16.certified 1 (by decide +kernel)⟩

def strip237Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(95/336), (17/60)⟩, ⟨(-13/16), (-3/4)⟩, strip237From16.certified 2 (by decide +kernel)⟩

def strip237Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(79/280), (17/60)⟩, ⟨(-3/4), (-1/2)⟩, strip237From16.certified 3 (by decide +kernel)⟩

def strip237Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(79/280), (17/60)⟩, ⟨(-1/2), 0⟩, strip237From16.certified 4 (by decide +kernel)⟩

def strip237Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(79/280), (17/60)⟩, ⟨(-1/2), (-1/4)⟩, strip237From16.certified 5 (by decide +kernel)⟩

def strip237Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(79/280), (17/60)⟩, ⟨(-1/4), 0⟩, strip237From16.certified 6 (by decide +kernel)⟩

def strip237Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(79/280), (17/60)⟩, ⟨0, (1/2)⟩, strip237From16.certified 7 (by decide +kernel)⟩

def strip237Box0 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(-84431/50000), (-80313/100000)⟩, (519/3125), (4533/5000), (47411/100000), (74247/100000), (519/3125), (10791/100000), (3112982459282326985634835393414168545171932863867744376957/2385342030846057034100345098776457182827247637818750000000), ⟨(4500425149/10000000000), (461990861/1000000000)⟩, ⟨(-39006350385091/50000000000000), (-361442644991637/1000000000000000)⟩⟩,
   [⟨⟨(79/280), (17/60)⟩, [strip237Cell0, strip237Cell1, strip237Cell2]⟩]⟩

theorem strip237Box0_checked : strip237Box0.check 16 = true := by decide +kernel

def strip237Box1 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(-42409/25000), (-80313/100000)⟩, (19169/100000), (89297/100000), (49653/100000), (76301/100000), (19169/100000), (11947/100000), (2768058991004996947850652649691574721471479693876702649892921/2133757219094659473252697479378382152981653755864050000000000), ⟨(4500425149/10000000000), (4637199377/10000000000)⟩, ⟨(-196658988379193/250000000000000), (-361442644991637/1000000000000000)⟩⟩,
   [⟨⟨(79/280), (95/336)⟩, [strip237Cell3, strip237Cell4, strip237Cell5]⟩,
    ⟨⟨(95/336), (17/60)⟩, [strip237Cell3, strip237Cell4, strip237Cell6]⟩]⟩

theorem strip237Box1_checked : strip237Box1.check 16 = true := by decide +kernel

def strip237Box2 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(-40157/50000), (17039/50000)⟩, (599/4000), (18301/20000), (10739/25000), (67859/100000), (599/4000), (9623/100000), (94177037426567115609283756425473186543276074155723616339817/72071131315355964466835770509362896145260650829350000000000), ⟨(4500425149/10000000000), (4608849429/10000000000)⟩, ⟨(-185077566520353/500000000000000), (78530185420731/500000000000000)⟩⟩,
   [⟨⟨(79/280), (17/60)⟩, [strip237Cell7, strip237Cell8, strip237Cell9]⟩]⟩

theorem strip237Box2_checked : strip237Box2.check 16 = true := by decide +kernel

def strip237Box3 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(-40157/50000), (17039/50000)⟩, (3863/20000), (89057/100000), (49211/100000), (36977/50000), (3863/20000), (12503/100000), (340995216243246750182394962624354643704412023229827475260249/261918462084954703506786106484283803961645735609450000000000), ⟨(4500425149/10000000000), (1159545791/2500000000)⟩, ⟨(-46563880329187/125000000000000), (19757500732849/125000000000000)⟩⟩,
   [⟨⟨(79/280), (95/336)⟩, [strip237Cell10, strip237Cell12, strip237Cell14, strip237Cell15]⟩,
    ⟨⟨(95/336), (17/60)⟩, [strip237Cell11, strip237Cell13, strip237Cell14, strip237Cell15]⟩]⟩

theorem strip237Box3_checked : strip237Box3.check 16 = true := by decide +kernel

def strip237Box4 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(-40157/50000), (17039/50000)⟩, (9537/50000), (44683/50000), (41957/100000), (18117/25000), (9537/50000), (5989/50000), (42083/32000), ⟨(4500425149/10000000000), (4636559129/10000000000)⟩, ⟨(-186190304943253/500000000000000), (79002330999031/500000000000000)⟩⟩,
   [⟨⟨(79/280), (95/336)⟩, [strip237Cell16, strip237Cell17, strip237Cell19, strip237Cell20]⟩,
    ⟨⟨(95/336), (17/60)⟩, [strip237Cell16, strip237Cell18, strip237Cell19, strip237Cell20]⟩]⟩

theorem strip237Box4_checked : strip237Box4.check 16 = true := by decide +kernel

def strip237Box5 : CountCover :=
  ⟨⟨⟨(79/280), (17/60)⟩, ⟨(34077/100000), (37117/25000)⟩, (793/3125), (10671/12500), (11239/20000), (83011/100000), (793/3125), (8207/50000), (98578582153512163704291682308197638132221784487/76401289776675754116903177310839769725000000000), ⟨(4500425149/10000000000), (4678841263/10000000000)⟩, ⟨(153360987802473/1000000000000000), (173664551158771/250000000000000)⟩⟩,
   [⟨⟨(79/280), (17/60)⟩, [strip237Cell21, strip237Cell22, strip237Cell23]⟩]⟩

theorem strip237Box5_checked : strip237Box5.check 16 = true := by decide +kernel

def strip237Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip237Box0, strip237Box0_checked⟩,
   ⟨strip237Box1, strip237Box1_checked⟩,
   ⟨strip237Box2, strip237Box2_checked⟩,
   ⟨strip237Box3, strip237Box3_checked⟩,
   ⟨strip237Box4, strip237Box4_checked⟩,
   ⟨strip237Box5, strip237Box5_checked⟩]

end Sharp.Step16.CountPlacement
