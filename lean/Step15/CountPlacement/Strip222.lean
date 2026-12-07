module

public import Step15.Cover.Strip222

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip222Cell0 : CountRectangle :=
  ⟨0, 3, ⟨(37/140), (223/840)⟩, ⟨(1/8), (3/16)⟩, strip222From0.certified 0 (by decide +kernel)⟩

def strip222Cell1 : CountRectangle :=
  ⟨1, 3, ⟨(37/140), (127/480)⟩, ⟨(3/16), (7/32)⟩, strip222From0.certified 1 (by decide +kernel)⟩

def strip222Cell2 : CountRectangle :=
  ⟨2, 3, ⟨(127/480), (89/336)⟩, ⟨(3/16), (7/32)⟩, strip222From0.certified 2 (by decide +kernel)⟩

def strip222Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(37/140), (89/336)⟩, ⟨(-25/32), (-3/4)⟩, strip222From0.certified 3 (by decide +kernel)⟩

def strip222Cell4 : CountRectangle :=
  ⟨4, 3, ⟨(89/336), (223/840)⟩, ⟨(3/16), (7/32)⟩, strip222From0.certified 4 (by decide +kernel)⟩

def strip222Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(89/336), (223/840)⟩, ⟨(-25/32), (-3/4)⟩, strip222From0.certified 5 (by decide +kernel)⟩

def strip222Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(37/140), (223/840)⟩, ⟨(-3/4), (-1/2)⟩, strip222From0.certified 6 (by decide +kernel)⟩

def strip222Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(37/140), (223/840)⟩, ⟨(-1/2), (-3/8)⟩, strip222From0.certified 7 (by decide +kernel)⟩

def strip222Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(663519557450353/2500000000000000), (223/840)⟩, ⟨(-3/8), (-1/4)⟩, strip222From0.certified 8 (by decide +kernel)⟩

def strip222Cell9 : CountRectangle :=
  ⟨9, 3, ⟨(37/140), (41424835504101/156250000000000)⟩, ⟨(1/8), (3/16)⟩, strip222From0.certified 9 (by decide +kernel)⟩

def strip222Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(37/140), (223/840)⟩, ⟨(-13/16), (-3/4)⟩, strip222From0.certified 10 (by decide +kernel)⟩

def strip222Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(37/140), (223/840)⟩, ⟨(-3/4), (-1/2)⟩, strip222From0.certified 11 (by decide +kernel)⟩

def strip222Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(37/140), (223/840)⟩, ⟨(-1/2), (-1/4)⟩, strip222From0.certified 12 (by decide +kernel)⟩

def strip222Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(37/140), (223/840)⟩, ⟨(-1/2), (-3/8)⟩, strip222From0.certified 13 (by decide +kernel)⟩

def strip222Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(37/140), (223/840)⟩, ⟨(-3/8), (-5/16)⟩, strip222From0.certified 14 (by decide +kernel)⟩

def strip222Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(37/140), (223/840)⟩, ⟨(-5/16), (-1/4)⟩, strip222From0.certified 15 (by decide +kernel)⟩

def strip222Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(37/140), (223/840)⟩, ⟨(-1/4), 0⟩, strip222From16.certified 0 (by decide +kernel)⟩

def strip222Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(37/140), (223/840)⟩, ⟨0, (1/8)⟩, strip222From16.certified 1 (by decide +kernel)⟩

def strip222Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(37/140), (223/840)⟩, ⟨(1/8), (3/16)⟩, strip222From16.certified 2 (by decide +kernel)⟩

def strip222Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(37/140), (223/840)⟩, ⟨(-1/2), (-3/8)⟩, strip222From16.certified 3 (by decide +kernel)⟩

def strip222Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(37/140), (89/336)⟩, ⟨(-3/8), (-5/16)⟩, strip222From16.certified 4 (by decide +kernel)⟩

def strip222Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(89/336), (223/840)⟩, ⟨(-3/8), (-5/16)⟩, strip222From16.certified 5 (by decide +kernel)⟩

def strip222Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(37/140), (127/480)⟩, ⟨(-5/16), (-19/64)⟩, strip222From16.certified 6 (by decide +kernel)⟩

def strip222Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(37/140), (127/480)⟩, ⟨(-19/64), (-9/32)⟩, strip222From16.certified 7 (by decide +kernel)⟩

def strip222Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(127/480), (89/336)⟩, ⟨(-5/16), (-19/64)⟩, strip222From16.certified 8 (by decide +kernel)⟩

def strip222Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(127/480), (89/336)⟩, ⟨(-19/64), (-9/32)⟩, strip222From16.certified 9 (by decide +kernel)⟩

def strip222Cell26 : CountRectangle :=
  ⟨26, 4, ⟨(37/140), (89/336)⟩, ⟨(-9/32), (-1/4)⟩, strip222From16.certified 10 (by decide +kernel)⟩

def strip222Cell27 : CountRectangle :=
  ⟨27, 4, ⟨(89/336), (297/1120)⟩, ⟨(-5/16), (-19/64)⟩, strip222From16.certified 11 (by decide +kernel)⟩

def strip222Cell28 : CountRectangle :=
  ⟨28, 4, ⟨(89/336), (297/1120)⟩, ⟨(-19/64), (-9/32)⟩, strip222From16.certified 12 (by decide +kernel)⟩

def strip222Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(297/1120), (223/840)⟩, ⟨(-5/16), (-19/64)⟩, strip222From16.certified 13 (by decide +kernel)⟩

def strip222Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(297/1120), (223/840)⟩, ⟨(-19/64), (-9/32)⟩, strip222From16.certified 14 (by decide +kernel)⟩

def strip222Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(89/336), (223/840)⟩, ⟨(-9/32), (-1/4)⟩, strip222From16.certified 15 (by decide +kernel)⟩

def strip222Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(37/140), (89/336)⟩, ⟨(-1/4), (-3/16)⟩, strip222From32.certified 0 (by decide +kernel)⟩

def strip222Cell33 : CountRectangle :=
  ⟨33, 4, ⟨(89/336), (223/840)⟩, ⟨(-1/4), (-3/16)⟩, strip222From32.certified 1 (by decide +kernel)⟩

def strip222Cell34 : CountRectangle :=
  ⟨34, 4, ⟨(37/140), (223/840)⟩, ⟨(-3/16), (-1/8)⟩, strip222From32.certified 2 (by decide +kernel)⟩

def strip222Cell35 : CountRectangle :=
  ⟨35, 4, ⟨(37/140), (223/840)⟩, ⟨(-1/8), 0⟩, strip222From32.certified 3 (by decide +kernel)⟩

def strip222Cell36 : CountRectangle :=
  ⟨36, 4, ⟨(37/140), (223/840)⟩, ⟨0, (1/8)⟩, strip222From32.certified 4 (by decide +kernel)⟩

def strip222Cell37 : CountRectangle :=
  ⟨37, 4, ⟨(37/140), (89/336)⟩, ⟨(1/8), (3/16)⟩, strip222From32.certified 5 (by decide +kernel)⟩

def strip222Cell38 : CountRectangle :=
  ⟨38, 4, ⟨(89/336), (223/840)⟩, ⟨(1/8), (3/16)⟩, strip222From32.certified 6 (by decide +kernel)⟩

def strip222Cell39 : CountRectangle :=
  ⟨39, 4, ⟨(37/140), (223/840)⟩, ⟨(1/8), (3/16)⟩, strip222From32.certified 7 (by decide +kernel)⟩

def strip222Cell40 : CountRectangle :=
  ⟨40, 4, ⟨(37/140), (89/336)⟩, ⟨(3/16), (1/4)⟩, strip222From32.certified 8 (by decide +kernel)⟩

def strip222Cell41 : CountRectangle :=
  ⟨41, 4, ⟨(89/336), (223/840)⟩, ⟨(3/16), (1/4)⟩, strip222From32.certified 9 (by decide +kernel)⟩

def strip222Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(37/140), (223/840)⟩, ⟨(-3/4), (-1/2)⟩, strip222From32.certified 10 (by decide +kernel)⟩

def strip222Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(37/140), (223/840)⟩, ⟨(-1/2), 0⟩, strip222From32.certified 11 (by decide +kernel)⟩

def strip222Cell44 : CountRectangle :=
  ⟨44, 4, ⟨(37/140), (89/336)⟩, ⟨(1/8), (3/16)⟩, strip222From32.certified 12 (by decide +kernel)⟩

def strip222Cell45 : CountRectangle :=
  ⟨45, 4, ⟨(89/336), (223/840)⟩, ⟨(1/8), (3/16)⟩, strip222From32.certified 13 (by decide +kernel)⟩

def strip222Cell46 : CountRectangle :=
  ⟨46, 4, ⟨(37/140), (89/336)⟩, ⟨(3/16), (1/4)⟩, strip222From32.certified 14 (by decide +kernel)⟩

def strip222Cell47 : CountRectangle :=
  ⟨47, 4, ⟨(89/336), (223/840)⟩, ⟨(3/16), (7/32)⟩, strip222From32.certified 15 (by decide +kernel)⟩

def strip222Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(89/336), (223/840)⟩, ⟨(-25/32), (-3/4)⟩, strip222From48.certified 0 (by decide +kernel)⟩

def strip222Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(37/140), (223/840)⟩, ⟨(-3/4), (-1/2)⟩, strip222From48.certified 1 (by decide +kernel)⟩

def strip222Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(37/140), (223/840)⟩, ⟨(-1/2), 0⟩, strip222From48.certified 2 (by decide +kernel)⟩

def strip222Box0 : CountCover :=
  ⟨⟨⟨(37/140), (223/840)⟩, ⟨(-21753/12500), (-80761/100000)⟩, (11737/50000), (85907/100000), (11767/20000), (4381/5000), (11737/50000), (14593/100000), (2773732364658452153183520297949945668088175854601/2061909443241203862936560475101179816050000000000), ⟨(2204760619/5000000000), (917927919/2000000000)⟩, ⟨(-19967686022007/25000000000000), (-178058672351059/500000000000000)⟩⟩,
   [⟨⟨(37/140), (127/480)⟩, [strip222Cell0, strip222Cell1, strip222Cell3, strip222Cell6, strip222Cell7]⟩,
    ⟨⟨(127/480), (89/336)⟩, [strip222Cell0, strip222Cell2, strip222Cell3, strip222Cell6, strip222Cell7]⟩,
    ⟨⟨(89/336), (663519557450353/2500000000000000)⟩, [strip222Cell0, strip222Cell4, strip222Cell5, strip222Cell6, strip222Cell7]⟩,
    ⟨⟨(663519557450353/2500000000000000), (223/840)⟩, [strip222Cell0, strip222Cell4, strip222Cell5, strip222Cell6, strip222Cell7, strip222Cell8]⟩]⟩

theorem strip222Box0_checked : strip222Box0.check 15 = true := by decide +kernel

def strip222Box1 : CountCover :=
  ⟨⟨⟨(37/140), (223/840)⟩, ⟨(-86241/50000), (-80761/100000)⟩, (5401/25000), (87353/100000), (52811/100000), (8017/10000), (5401/25000), (6267/50000), (601673069322341601302326207344743745027418831950807077655349903/448129920669545690519875186459992062070531660125174400000000000), ⟨(2204760619/5000000000), (286002383/625000000)⟩, ⟨(-24665131512303/31250000000000), (-178058672351059/500000000000000)⟩⟩,
   [⟨⟨(37/140), (41424835504101/156250000000000)⟩, [strip222Cell9, strip222Cell10, strip222Cell11, strip222Cell12]⟩,
    ⟨⟨(41424835504101/156250000000000), (223/840)⟩, [strip222Cell10, strip222Cell11, strip222Cell12]⟩]⟩

theorem strip222Box1_checked : strip222Box1.check 15 = true := by decide +kernel

def strip222Box2 : CountCover :=
  ⟨⟨⟨(37/140), (223/840)⟩, ⟨(-40381/50000), (7551/20000)⟩, (11737/50000), (85907/100000), (11543/20000), (21023/25000), (11737/50000), (14501/100000), (2773732364658452153183520297949945668088175854601/2061909443241203862936560475101179816050000000000), ⟨(2204760619/5000000000), (917927919/2000000000)⟩, ⟨(-37066847297139/100000000000000), (6931273716369/40000000000000)⟩⟩,
   [⟨⟨(37/140), (223/840)⟩, [strip222Cell13, strip222Cell14, strip222Cell15, strip222Cell16, strip222Cell17, strip222Cell18]⟩]⟩

theorem strip222Box2_checked : strip222Box2.check 15 = true := by decide +kernel

def strip222Box3 : CountCover :=
  ⟨⟨⟨(37/140), (223/840)⟩, ⟨(-40381/50000), (7551/20000)⟩, (25359/100000), (42397/50000), (26869/50000), (157/200), (25359/100000), (7457/50000), (10352107463832630873398939287220323961436716657167/7749244139714177423805981325487040384725000000000), ⟨(2204760619/5000000000), (1150827373/2500000000)⟩, ⟨(-46471560149113/125000000000000), (8689897493523/50000000000000)⟩⟩,
   [⟨⟨(37/140), (127/480)⟩, [strip222Cell19, strip222Cell20, strip222Cell22, strip222Cell23, strip222Cell26, strip222Cell32, strip222Cell34, strip222Cell35, strip222Cell36, strip222Cell37]⟩,
    ⟨⟨(127/480), (89/336)⟩, [strip222Cell19, strip222Cell20, strip222Cell24, strip222Cell25, strip222Cell26, strip222Cell32, strip222Cell34, strip222Cell35, strip222Cell36, strip222Cell37]⟩,
    ⟨⟨(89/336), (297/1120)⟩, [strip222Cell19, strip222Cell21, strip222Cell27, strip222Cell28, strip222Cell31, strip222Cell33, strip222Cell34, strip222Cell35, strip222Cell36, strip222Cell38]⟩,
    ⟨⟨(297/1120), (223/840)⟩, [strip222Cell19, strip222Cell21, strip222Cell29, strip222Cell30, strip222Cell31, strip222Cell33, strip222Cell34, strip222Cell35, strip222Cell36, strip222Cell38]⟩]⟩

theorem strip222Box3_checked : strip222Box3.check 15 = true := by decide +kernel

def strip222Box4 : CountCover :=
  ⟨⟨⟨(37/140), (223/840)⟩, ⟨(18877/50000), (15627/10000)⟩, (11737/50000), (85907/100000), (29293/50000), (8687/10000), (11737/50000), (14579/100000), (2773732364658452153183520297949945668088175854601/2061909443241203862936560475101179816050000000000), ⟨(2204760619/5000000000), (917927919/2000000000)⟩, ⟨(41619266204863/250000000000000), (14344459590213/20000000000000)⟩⟩,
   [⟨⟨(37/140), (89/336)⟩, [strip222Cell39, strip222Cell40, strip222Cell42, strip222Cell43]⟩,
    ⟨⟨(89/336), (223/840)⟩, [strip222Cell39, strip222Cell41, strip222Cell42, strip222Cell43]⟩]⟩

theorem strip222Box4_checked : strip222Box4.check 15 = true := by decide +kernel

def strip222Box5 : CountCover :=
  ⟨⟨⟨(37/140), (223/840)⟩, ⟨(18877/50000), (15627/10000)⟩, (6179/25000), (85243/100000), (1353/2500), (40289/50000), (6179/25000), (14561/100000), (62322047823319658880846556338536619547504706177839/46611969100042336744898125833461947195950000000000), ⟨(2204760619/5000000000), (919730213/2000000000)⟩, ⟨(41619266204863/250000000000000), (14372624038551/20000000000000)⟩⟩,
   [⟨⟨(37/140), (89/336)⟩, [strip222Cell44, strip222Cell46, strip222Cell49, strip222Cell50]⟩,
    ⟨⟨(89/336), (223/840)⟩, [strip222Cell45, strip222Cell47, strip222Cell48, strip222Cell49, strip222Cell50]⟩]⟩

theorem strip222Box5_checked : strip222Box5.check 15 = true := by decide +kernel

def strip222Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip222Box0, strip222Box0_checked⟩,
   ⟨strip222Box1, strip222Box1_checked⟩,
   ⟨strip222Box2, strip222Box2_checked⟩,
   ⟨strip222Box3, strip222Box3_checked⟩,
   ⟨strip222Box4, strip222Box4_checked⟩,
   ⟨strip222Box5, strip222Box5_checked⟩]

end Sharp.Step15.CountPlacement
