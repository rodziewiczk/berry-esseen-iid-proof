module

public import Step15.Cover.Strip234

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip234Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(39/140), (47/168)⟩, ⟨(-3/4), (-1/2)⟩, strip234From0.certified 0 (by decide +kernel)⟩

def strip234Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(39/140), (47/168)⟩, ⟨(-1/2), (-3/8)⟩, strip234From0.certified 1 (by decide +kernel)⟩

def strip234Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(39/140), (47/168)⟩, ⟨(-3/8), (-5/16)⟩, strip234From0.certified 2 (by decide +kernel)⟩

def strip234Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(39/140), (47/168)⟩, ⟨(-5/16), (-1/4)⟩, strip234From0.certified 3 (by decide +kernel)⟩

def strip234Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(39/140), (47/168)⟩, ⟨(-1/4), 0⟩, strip234From0.certified 4 (by decide +kernel)⟩

def strip234Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(39/140), (47/168)⟩, ⟨(-3/4), (-1/2)⟩, strip234From0.certified 5 (by decide +kernel)⟩

def strip234Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(39/140), (47/168)⟩, ⟨(-1/2), (-3/8)⟩, strip234From0.certified 6 (by decide +kernel)⟩

def strip234Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(39/140), (47/168)⟩, ⟨(-3/8), (-1/4)⟩, strip234From0.certified 7 (by decide +kernel)⟩

def strip234Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(39/140), (47/168)⟩, ⟨(-1/4), 0⟩, strip234From0.certified 8 (by decide +kernel)⟩

def strip234Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(39/140), (47/168)⟩, ⟨(-1/2), 0⟩, strip234From0.certified 9 (by decide +kernel)⟩

def strip234Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(39/140), (47/168)⟩, ⟨0, (1/4)⟩, strip234From0.certified 10 (by decide +kernel)⟩

def strip234Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(39/140), (47/168)⟩, ⟨(1/4), (1/2)⟩, strip234From0.certified 11 (by decide +kernel)⟩

def strip234Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(39/140), (47/168)⟩, ⟨(-1/4), 0⟩, strip234From0.certified 12 (by decide +kernel)⟩

def strip234Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(39/140), (47/168)⟩, ⟨0, (1/8)⟩, strip234From0.certified 13 (by decide +kernel)⟩

def strip234Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(39/140), (67/240)⟩, ⟨(1/8), (3/16)⟩, strip234From0.certified 14 (by decide +kernel)⟩

def strip234Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(67/240), (47/168)⟩, ⟨(1/8), (3/16)⟩, strip234From0.certified 15 (by decide +kernel)⟩

def strip234Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(39/140), (67/240)⟩, ⟨(-13/16), (-3/4)⟩, strip234From16.certified 0 (by decide +kernel)⟩

def strip234Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(67/240), (47/168)⟩, ⟨(-13/16), (-3/4)⟩, strip234From16.certified 1 (by decide +kernel)⟩

def strip234Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(39/140), (47/168)⟩, ⟨(-3/4), (-1/2)⟩, strip234From16.certified 2 (by decide +kernel)⟩

def strip234Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(39/140), (47/168)⟩, ⟨(-1/4), 0⟩, strip234From16.certified 3 (by decide +kernel)⟩

def strip234Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(39/140), (47/168)⟩, ⟨0, (1/8)⟩, strip234From16.certified 4 (by decide +kernel)⟩

def strip234Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(39/140), (67/240)⟩, ⟨(1/8), (3/16)⟩, strip234From16.certified 5 (by decide +kernel)⟩

def strip234Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(67/240), (47/168)⟩, ⟨(1/8), (3/16)⟩, strip234From16.certified 6 (by decide +kernel)⟩

def strip234Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(39/140), (47/168)⟩, ⟨(-13/16), (-3/4)⟩, strip234From16.certified 7 (by decide +kernel)⟩

def strip234Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(39/140), (47/168)⟩, ⟨(-3/4), (-1/2)⟩, strip234From16.certified 8 (by decide +kernel)⟩

def strip234Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(39/140), (47/168)⟩, ⟨(-3/4), (-1/2)⟩, strip234From16.certified 9 (by decide +kernel)⟩

def strip234Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(39/140), (47/168)⟩, ⟨(-1/2), 0⟩, strip234From16.certified 10 (by decide +kernel)⟩

def strip234Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(39/140), (47/168)⟩, ⟨(-3/4), (-1/2)⟩, strip234From16.certified 11 (by decide +kernel)⟩

def strip234Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(39/140), (47/168)⟩, ⟨(-1/2), 0⟩, strip234From16.certified 12 (by decide +kernel)⟩

def strip234Box0 : CountCover :=
  ⟨⟨⟨(39/140), (47/168)⟩, ⟨(-170191/100000), (-15931/20000)⟩, (5713/25000), (86007/100000), (28437/50000), (213/250), (5713/25000), (3763/25000), (8239234462697986395743109013367411759328050192529/6311373506662499100432717220431554340568000000000), ⟨(2241480469/5000000000), (4655425309/10000000000)⟩, ⟨(-792311488764019/1000000000000000), (-35709025351639/100000000000000)⟩⟩,
   [⟨⟨(39/140), (47/168)⟩, [strip234Cell0, strip234Cell1, strip234Cell2, strip234Cell3, strip234Cell4]⟩]⟩

theorem strip234Box0_checked : strip234Box0.check 15 = true := by decide +kernel

def strip234Box1 : CountCover :=
  ⟨⟨⟨(39/140), (47/168)⟩, ⟨(-169779/100000), (-15931/20000)⟩, (5331/25000), (87209/100000), (12987/25000), (78991/100000), (5331/25000), (657/5000), (1287881279607781138200371646272157403406716381768446829652191/989610735515090368261897222576778003192164488270156000000000), ⟨(2241480469/5000000000), (4644471783/10000000000)⟩, ⟨(-788533774845957/1000000000000000), (-35709025351639/100000000000000)⟩⟩,
   [⟨⟨(39/140), (47/168)⟩, [strip234Cell5, strip234Cell6, strip234Cell7, strip234Cell8]⟩]⟩

theorem strip234Box1_checked : strip234Box1.check 15 = true := by decide +kernel

def strip234Box2 : CountCover :=
  ⟨⟨⟨(39/140), (47/168)⟩, ⟨(-9957/12500), (9623/25000)⟩, (1573/10000), (90547/100000), (21793/50000), (34233/50000), (1573/10000), (9797/100000), (778923734690062540240659003517254883113366751795475250289361/593013988910232666175977539746089140507274300649536000000000), ⟨(2241480469/5000000000), (1151037163/2500000000)⟩, ⟨(-11460877031991/31250000000000), (11076430619549/62500000000000)⟩⟩,
   [⟨⟨(39/140), (47/168)⟩, [strip234Cell9, strip234Cell10, strip234Cell11]⟩]⟩

theorem strip234Box2_checked : strip234Box2.check 15 = true := by decide +kernel

def strip234Box3 : CountCover :=
  ⟨⟨⟨(39/140), (47/168)⟩, ⟨(-9957/12500), (9623/25000)⟩, (10647/50000), (21769/25000), (6391/12500), (9511/12500), (10647/50000), (1693/12500), (148881587191606176623802017940951482584385810466946950756679/113976665086023431165841598252104107991301041407712000000000), ⟨(2241480469/5000000000), (4644256469/10000000000)⟩, ⟨(-46242861661833/125000000000000), (44691680001187/250000000000000)⟩⟩,
   [⟨⟨(39/140), (67/240)⟩, [strip234Cell12, strip234Cell13, strip234Cell14, strip234Cell16, strip234Cell18]⟩,
    ⟨⟨(67/240), (47/168)⟩, [strip234Cell12, strip234Cell13, strip234Cell15, strip234Cell17, strip234Cell18]⟩]⟩

theorem strip234Box3_checked : strip234Box3.check 15 = true := by decide +kernel

def strip234Box4 : CountCover :=
  ⟨⟨⟨(39/140), (47/168)⟩, ⟨(-9957/12500), (9623/25000)⟩, (22967/100000), (86663/100000), (1101/2500), (38467/50000), (22967/100000), (2771/20000), (12961/9600), ⟨(2241480469/5000000000), (4656248649/10000000000)⟩, ⟨(-46362267798093/125000000000000), (44807080749327/250000000000000)⟩⟩,
   [⟨⟨(39/140), (67/240)⟩, [strip234Cell19, strip234Cell20, strip234Cell21, strip234Cell23, strip234Cell24]⟩,
    ⟨⟨(67/240), (47/168)⟩, [strip234Cell19, strip234Cell20, strip234Cell22, strip234Cell23, strip234Cell24]⟩]⟩

theorem strip234Box4_checked : strip234Box4.check 15 = true := by decide +kernel

def strip234Box5 : CountCover :=
  ⟨⟨⟨(39/140), (47/168)⟩, ⟨(38491/100000), (156639/100000)⟩, (22869/100000), (17199/20000), (56633/100000), (84657/100000), (22869/100000), (15049/100000), (24715858214735219419084314682619169805094097778009/18932985866776278849078729739465777165608000000000), ⟨(2241480469/5000000000), (465554703/1000000000)⟩, ⟨(86276824732279/500000000000000), (72924023123217/100000000000000)⟩⟩,
   [⟨⟨(39/140), (47/168)⟩, [strip234Cell25, strip234Cell26]⟩]⟩

theorem strip234Box5_checked : strip234Box5.check 15 = true := by decide +kernel

def strip234Box6 : CountCover :=
  ⟨⟨⟨(39/140), (47/168)⟩, ⟨(38491/100000), (156639/100000)⟩, (23171/100000), (4297/5000), (26319/50000), (39571/50000), (23171/100000), (14397/100000), (1290777504998484921225142532656258087550782601895466624684679/993778385077938942840546658836578259601322352021444000000000), ⟨(2241480469/5000000000), (4657708823/10000000000)⟩, ⟨(86276824732279/500000000000000), (729578852325897/1000000000000000)⟩⟩,
   [⟨⟨(39/140), (47/168)⟩, [strip234Cell27, strip234Cell28]⟩]⟩

theorem strip234Box6_checked : strip234Box6.check 15 = true := by decide +kernel

def strip234Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip234Box0, strip234Box0_checked⟩,
   ⟨strip234Box1, strip234Box1_checked⟩,
   ⟨strip234Box2, strip234Box2_checked⟩,
   ⟨strip234Box3, strip234Box3_checked⟩,
   ⟨strip234Box4, strip234Box4_checked⟩,
   ⟨strip234Box5, strip234Box5_checked⟩,
   ⟨strip234Box6, strip234Box6_checked⟩]

end Sharp.Step15.CountPlacement
