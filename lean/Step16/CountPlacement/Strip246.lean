module

public import Step16.Cover.Strip246

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip246Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(41/140), (247/840)⟩, ⟨(-1/2), 0⟩, strip246From0.certified 0 (by decide +kernel)⟩

def strip246Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(41/140), (247/840)⟩, ⟨0, (1/8)⟩, strip246From0.certified 1 (by decide +kernel)⟩

def strip246Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(41/140), (247/840)⟩, ⟨(1/8), (3/16)⟩, strip246From0.certified 2 (by decide +kernel)⟩

def strip246Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(41/140), (247/840)⟩, ⟨(-13/16), (-3/4)⟩, strip246From0.certified 3 (by decide +kernel)⟩

def strip246Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(41/140), (247/840)⟩, ⟨(-3/4), (-1/2)⟩, strip246From0.certified 4 (by decide +kernel)⟩

def strip246Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(41/140), (247/840)⟩, ⟨(-1/2), 0⟩, strip246From0.certified 5 (by decide +kernel)⟩

def strip246Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(41/140), (247/840)⟩, ⟨0, (1/8)⟩, strip246From0.certified 6 (by decide +kernel)⟩

def strip246Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(41/140), (493/1680)⟩, ⟨(1/8), (3/16)⟩, strip246From0.certified 7 (by decide +kernel)⟩

def strip246Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(493/1680), (247/840)⟩, ⟨(1/8), (3/16)⟩, strip246From0.certified 8 (by decide +kernel)⟩

def strip246Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(41/140), (493/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip246From0.certified 9 (by decide +kernel)⟩

def strip246Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(493/1680), (247/840)⟩, ⟨(-13/16), (-3/4)⟩, strip246From0.certified 10 (by decide +kernel)⟩

def strip246Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(41/140), (247/840)⟩, ⟨(-3/4), (-1/2)⟩, strip246From0.certified 11 (by decide +kernel)⟩

def strip246Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(41/140), (247/840)⟩, ⟨(-11/16), (-5/8)⟩, strip246From0.certified 12 (by decide +kernel)⟩

def strip246Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(41/140), (247/840)⟩, ⟨(-5/8), (-1/2)⟩, strip246From0.certified 13 (by decide +kernel)⟩

def strip246Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(41/140), (247/840)⟩, ⟨(-1/2), (-3/8)⟩, strip246From0.certified 14 (by decide +kernel)⟩

def strip246Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(41/140), (247/840)⟩, ⟨(-3/8), (-5/16)⟩, strip246From0.certified 15 (by decide +kernel)⟩

def strip246Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(41/140), (247/840)⟩, ⟨(-5/16), (-1/4)⟩, strip246From16.certified 0 (by decide +kernel)⟩

def strip246Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(41/140), (247/840)⟩, ⟨(-1/4), 0⟩, strip246From16.certified 1 (by decide +kernel)⟩

def strip246Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(41/140), (247/840)⟩, ⟨(-1/2), 0⟩, strip246From16.certified 2 (by decide +kernel)⟩

def strip246Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(41/140), (247/840)⟩, ⟨0, (1/4)⟩, strip246From16.certified 3 (by decide +kernel)⟩

def strip246Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(41/140), (247/840)⟩, ⟨(1/4), (1/2)⟩, strip246From16.certified 4 (by decide +kernel)⟩

def strip246Box0 : CountCover :=
  ⟨⟨⟨(41/140), (247/840)⟩, ⟨(-83287/50000), (-77291/100000)⟩, (8083/50000), (45361/50000), (45881/100000), (1439/2000), (8083/50000), (10997/100000), (4755113060128590569635934194308636764294383343062611889521541/3726397058096517293932066135315917955892528796890910000000000), ⟨(455073441/1000000000), (4665697877/10000000000)⟩, ⟨(-388591979081699/500000000000000), (-35173081328331/100000000000000)⟩⟩,
   [⟨⟨(41/140), (247/840)⟩, [strip246Cell0, strip246Cell1, strip246Cell2, strip246Cell3, strip246Cell4]⟩]⟩

theorem strip246Box0_checked : strip246Box0.check 16 = true := by decide +kernel

def strip246Box1 : CountCover :=
  ⟨⟨⟨(41/140), (247/840)⟩, ⟨(-33639/20000), (-77291/100000)⟩, (1167/6250), (89359/100000), (48001/100000), (73907/100000), (1167/6250), (6089/50000), (46019495730151887840574621003597251251059576978576480506837681/36257588912907621938999798705524222784187288239580560000000000), ⟨(455073441/1000000000), (4682452529/10000000000)⟩, ⟨(-157513020623031/200000000000000), (-35173081328331/100000000000000)⟩⟩,
   [⟨⟨(41/140), (493/1680)⟩, [strip246Cell5, strip246Cell6, strip246Cell7, strip246Cell9, strip246Cell11]⟩,
    ⟨⟨(493/1680), (247/840)⟩, [strip246Cell5, strip246Cell6, strip246Cell8, strip246Cell10, strip246Cell11]⟩]⟩

theorem strip246Box1_checked : strip246Box1.check 16 = true := by decide +kernel

def strip246Box2 : CountCover :=
  ⟨⟨⟨(41/140), (247/840)⟩, ⟨(-19323/25000), (36093/100000)⟩, (12133/50000), (17163/20000), (26453/50000), (19499/25000), (12133/50000), (16269/100000), (4506062950528986850706939819280498920667502312646333620089/3563368825462369425573940349431296958245895444640000000000), ⟨(455073441/1000000000), (2359819203/5000000000)⟩, ⟨(-45598786459569/125000000000000), (85172954493879/500000000000000)⟩⟩,
   [⟨⟨(41/140), (247/840)⟩, [strip246Cell12, strip246Cell13, strip246Cell14, strip246Cell15, strip246Cell16, strip246Cell17]⟩]⟩

theorem strip246Box2_checked : strip246Box2.check 16 = true := by decide +kernel

def strip246Box3 : CountCover :=
  ⟨⟨⟨(41/140), (247/840)⟩, ⟨(9023/25000), (37369/25000)⟩, (1897/10000), (89179/100000), (24091/50000), (73953/100000), (1897/10000), (12377/100000), (138571506036448926031117586895756523401357562452982799306863787/109205997372724219538889845127659458320977453501985120000000000), ⟨(455073441/1000000000), (936888183/2000000000)⟩, ⟨(4106127658143/25000000000000), (35010574510527/50000000000000)⟩⟩,
   [⟨⟨(41/140), (247/840)⟩, [strip246Cell18, strip246Cell19, strip246Cell20]⟩]⟩

theorem strip246Box3_checked : strip246Box3.check 16 = true := by decide +kernel

def strip246Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip246Box0, strip246Box0_checked⟩,
   ⟨strip246Box1, strip246Box1_checked⟩,
   ⟨strip246Box2, strip246Box2_checked⟩,
   ⟨strip246Box3, strip246Box3_checked⟩]

end Sharp.Step16.CountPlacement
