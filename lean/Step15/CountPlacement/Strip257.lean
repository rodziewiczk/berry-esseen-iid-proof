module

public import Step15.Cover.Strip257

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip257Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(257/840), (43/140)⟩, ⟨(-1/2), 0⟩, strip257From0.certified 0 (by decide +kernel)⟩

def strip257Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(257/840), (43/140)⟩, ⟨0, (1/16)⟩, strip257From0.certified 1 (by decide +kernel)⟩

def strip257Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(257/840), (103/336)⟩, ⟨(1/16), (1/8)⟩, strip257From0.certified 2 (by decide +kernel)⟩

def strip257Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(103/336), (43/140)⟩, ⟨(1/16), (1/8)⟩, strip257From0.certified 3 (by decide +kernel)⟩

def strip257Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(257/840), (103/336)⟩, ⟨(1/8), (5/32)⟩, strip257From0.certified 4 (by decide +kernel)⟩

def strip257Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(257/840), (49/160)⟩, ⟨(5/32), (3/16)⟩, strip257From0.certified 5 (by decide +kernel)⟩

def strip257Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(49/160), (103/336)⟩, ⟨(5/32), (3/16)⟩, strip257From0.certified 6 (by decide +kernel)⟩

def strip257Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(103/336), (43/140)⟩, ⟨(1/8), (3/16)⟩, strip257From0.certified 7 (by decide +kernel)⟩

def strip257Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(257/840), (103/336)⟩, ⟨(-13/16), (-3/4)⟩, strip257From0.certified 8 (by decide +kernel)⟩

def strip257Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(103/336), (43/140)⟩, ⟨(-13/16), (-3/4)⟩, strip257From0.certified 9 (by decide +kernel)⟩

def strip257Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(257/840), (43/140)⟩, ⟨(-1/2), 0⟩, strip257From0.certified 10 (by decide +kernel)⟩

def strip257Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(257/840), (43/140)⟩, ⟨0, (1/16)⟩, strip257From0.certified 11 (by decide +kernel)⟩

def strip257Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(257/840), (103/336)⟩, ⟨(1/16), (1/8)⟩, strip257From0.certified 12 (by decide +kernel)⟩

def strip257Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(103/336), (43/140)⟩, ⟨(1/16), (1/8)⟩, strip257From0.certified 13 (by decide +kernel)⟩

def strip257Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(257/840), (103/336)⟩, ⟨(1/8), (3/16)⟩, strip257From0.certified 14 (by decide +kernel)⟩

def strip257Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(103/336), (43/140)⟩, ⟨(1/8), (3/16)⟩, strip257From0.certified 15 (by decide +kernel)⟩

def strip257Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(257/840), (43/140)⟩, ⟨(-13/16), (-3/4)⟩, strip257From16.certified 0 (by decide +kernel)⟩

def strip257Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(257/840), (43/140)⟩, ⟨(-13/16), (-3/4)⟩, strip257From16.certified 1 (by decide +kernel)⟩

def strip257Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(257/840), (43/140)⟩, ⟨(-3/4), (-1/2)⟩, strip257From16.certified 2 (by decide +kernel)⟩

def strip257Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(257/840), (43/140)⟩, ⟨(-1/2), 0⟩, strip257From16.certified 3 (by decide +kernel)⟩

def strip257Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(257/840), (43/140)⟩, ⟨(-13/16), (-3/4)⟩, strip257From16.certified 4 (by decide +kernel)⟩

def strip257Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(257/840), (43/140)⟩, ⟨(-3/4), (-1/2)⟩, strip257From16.certified 5 (by decide +kernel)⟩

def strip257Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(257/840), (43/140)⟩, ⟨(-1/2), 0⟩, strip257From16.certified 6 (by decide +kernel)⟩

def strip257Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(257/840), (103/336)⟩, ⟨(-13/16), (-3/4)⟩, strip257From16.certified 7 (by decide +kernel)⟩

def strip257Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(103/336), (43/140)⟩, ⟨(-13/16), (-3/4)⟩, strip257From16.certified 8 (by decide +kernel)⟩

def strip257Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(257/840), (43/140)⟩, ⟨(-3/4), (-1/2)⟩, strip257From16.certified 9 (by decide +kernel)⟩

def strip257Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(257/840), (43/140)⟩, ⟨(-1/2), 0⟩, strip257From16.certified 10 (by decide +kernel)⟩

def strip257Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(257/840), (103/336)⟩, ⟨(-25/32), (-3/4)⟩, strip257From16.certified 11 (by decide +kernel)⟩

def strip257Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(103/336), (43/140)⟩, ⟨(-25/32), (-3/4)⟩, strip257From16.certified 12 (by decide +kernel)⟩

def strip257Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(257/840), (43/140)⟩, ⟨(-3/4), (-1/2)⟩, strip257From16.certified 13 (by decide +kernel)⟩

def strip257Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(257/840), (43/140)⟩, ⟨(-1/2), (-1/4)⟩, strip257From16.certified 14 (by decide +kernel)⟩

def strip257Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(257/840), (43/140)⟩, ⟨(-1/4), 0⟩, strip257From16.certified 15 (by decide +kernel)⟩

def strip257Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(257/840), (1004870948833957/3281250000000000)⟩, ⟨(-15/64), (-7/32)⟩, strip257From32.certified 0 (by decide +kernel)⟩

def strip257Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(1004870948833957/3281250000000000), (23948467801617/78125000000000)⟩, ⟨(-15/64), (-7/32)⟩, strip257From32.certified 1 (by decide +kernel)⟩

def strip257Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(257/840), (103/336)⟩, ⟨(-7/32), (-3/16)⟩, strip257From32.certified 2 (by decide +kernel)⟩

def strip257Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(103/336), (43/140)⟩, ⟨(-7/32), (-3/16)⟩, strip257From32.certified 3 (by decide +kernel)⟩

def strip257Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(257/840), (43/140)⟩, ⟨(-3/16), (-1/8)⟩, strip257From32.certified 4 (by decide +kernel)⟩

def strip257Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(257/840), (43/140)⟩, ⟨(-1/8), 0⟩, strip257From32.certified 5 (by decide +kernel)⟩

def strip257Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(257/840), (43/140)⟩, ⟨0, (1/4)⟩, strip257From32.certified 6 (by decide +kernel)⟩

def strip257Cell39 : CountRectangle :=
  ⟨39, 6, ⟨(257/840), (43/140)⟩, ⟨(-3/4), (-1/2)⟩, strip257From32.certified 7 (by decide +kernel)⟩

def strip257Box0 : CountCover :=
  ⟨⟨⟨(257/840), (43/140)⟩, ⟨(-82479/50000), (-3111/4000)⟩, (17727/100000), (22211/25000), (9563/20000), (73531/100000), (17727/100000), (12801/100000), (7662129046178097038498516148989987686228537873188356034137/6171797420470609508345230340290360747988929497743359375000), ⟨(4608096369/10000000000), (4739452737/10000000000)⟩, ⟨(-390905322295023/500000000000000), (-14335787803959/40000000000000)⟩⟩,
   [⟨⟨(257/840), (49/160)⟩, [strip257Cell0, strip257Cell1, strip257Cell2, strip257Cell4, strip257Cell5, strip257Cell8]⟩,
    ⟨⟨(49/160), (103/336)⟩, [strip257Cell0, strip257Cell1, strip257Cell2, strip257Cell4, strip257Cell6, strip257Cell8]⟩,
    ⟨⟨(103/336), (43/140)⟩, [strip257Cell0, strip257Cell1, strip257Cell3, strip257Cell7, strip257Cell9]⟩]⟩

theorem strip257Box0_checked : strip257Box0.check 15 = true := by decide +kernel

def strip257Box1 : CountCover :=
  ⟨⟨⟨(257/840), (43/140)⟩, ⟨(-31999/20000), (-3111/4000)⟩, (17377/100000), (89161/100000), (46861/100000), (4519/6250), (17377/100000), (2997/25000), (440932872636593932366388079664009829956663821516286432901307861/356407990885696262308813494629882474421341528362286900000000000), ⟨(4608096369/10000000000), (4736990491/10000000000)⟩, ⟨(-151578958721509/200000000000000), (-14335787803959/40000000000000)⟩⟩,
   [⟨⟨(257/840), (103/336)⟩, [strip257Cell10, strip257Cell11, strip257Cell12, strip257Cell14, strip257Cell16]⟩,
    ⟨⟨(103/336), (43/140)⟩, [strip257Cell10, strip257Cell11, strip257Cell13, strip257Cell15, strip257Cell16]⟩]⟩

theorem strip257Box1_checked : strip257Box1.check 15 = true := by decide +kernel

def strip257Box2 : CountCover :=
  ⟨⟨⟨(257/840), (43/140)⟩, ⟨(-4861/6250), (7949/20000)⟩, (1543/10000), (18039/20000), (8399/20000), (32993/50000), (1543/10000), (10979/100000), (32600929955762655161665312037517877617374834563408775930236749/26240580433886463183041611910633163976690993297824725000000000), ⟨(4608096369/10000000000), (4723269939/10000000000)⟩, ⟨(-22959815173479/62500000000000), (37545272745111/200000000000000)⟩⟩,
   [⟨⟨(257/840), (43/140)⟩, [strip257Cell17, strip257Cell18, strip257Cell19]⟩]⟩

theorem strip257Box2_checked : strip257Box2.check 15 = true := by decide +kernel

def strip257Box3 : CountCover :=
  ⟨⟨⟨(257/840), (43/140)⟩, ⟨(-4861/6250), (7949/20000)⟩, (2573/12500), (21739/25000), (1564/3125), (15011/20000), (2573/12500), (3001/20000), (42083/32000), ⟨(4608096369/10000000000), (2379752031/5000000000)⟩, ⟨(-11567974622691/31250000000000), (18916648894419/100000000000000)⟩⟩,
   [⟨⟨(257/840), (43/140)⟩, [strip257Cell20, strip257Cell21, strip257Cell22]⟩]⟩

theorem strip257Box3_checked : strip257Box3.check 15 = true := by decide +kernel

def strip257Box4 : CountCover :=
  ⟨⟨⟨(257/840), (43/140)⟩, ⟨(-4861/6250), (7949/20000)⟩, (373/2000), (44109/50000), (47683/100000), (14407/20000), (373/2000), (533/4000), (39092451374605724854493335918630945220412012991093413185663/31523147437632241488290628215167232004528386582012500000000), ⟨(4608096369/10000000000), (949187981/2000000000)⟩, ⟨(-4614002775641/12500000000000), (7545095260969/40000000000000)⟩⟩,
   [⟨⟨(257/840), (103/336)⟩, [strip257Cell23, strip257Cell25, strip257Cell26]⟩,
    ⟨⟨(103/336), (43/140)⟩, [strip257Cell24, strip257Cell25, strip257Cell26]⟩]⟩

theorem strip257Box4_checked : strip257Box4.check 15 = true := by decide +kernel

def strip257Box5 : CountCover :=
  ⟨⟨⟨(257/840), (43/140)⟩, ⟨(-4861/6250), (7949/20000)⟩, (10053/50000), (43843/50000), (2087/5000), (73451/100000), (10053/50000), (431/3125), (119527/96000), ⟨(4608096369/10000000000), (1189038799/2500000000)⟩, ⟨(-5779917601939/15625000000000), (9451669413251/50000000000000)⟩⟩,
   [⟨⟨(257/840), (103/336)⟩, [strip257Cell27, strip257Cell29, strip257Cell30, strip257Cell31]⟩,
    ⟨⟨(103/336), (43/140)⟩, [strip257Cell28, strip257Cell29, strip257Cell30, strip257Cell31]⟩]⟩

theorem strip257Box5_checked : strip257Box5.check 15 = true := by decide +kernel

def strip257Box6 : CountCover :=
  ⟨⟨⟨(257/840), (43/140)⟩, ⟨(1242/3125), (31453/20000)⟩, (25823/100000), (41769/50000), (56017/100000), (2579/3125), (25823/100000), (4573/25000), (612893865996235455048003021620370429113165804731632349921112658800446903/498092106845183628939185302663163442498118842316894947052767700000000000), ⟨(4608096369/10000000000), (4796055211/10000000000)⟩, ⟨(2861627845149/15625000000000), (150850324551583/200000000000000)⟩⟩,
   [⟨⟨(257/840), (1004870948833957/3281250000000000)⟩, [strip257Cell32, strip257Cell34, strip257Cell36, strip257Cell37, strip257Cell38, strip257Cell39]⟩,
    ⟨⟨(1004870948833957/3281250000000000), (23948467801617/78125000000000)⟩, [strip257Cell33, strip257Cell34, strip257Cell36, strip257Cell37, strip257Cell38, strip257Cell39]⟩,
    ⟨⟨(23948467801617/78125000000000), (103/336)⟩, [strip257Cell34, strip257Cell36, strip257Cell37, strip257Cell38, strip257Cell39]⟩,
    ⟨⟨(103/336), (43/140)⟩, [strip257Cell35, strip257Cell36, strip257Cell37, strip257Cell38, strip257Cell39]⟩]⟩

theorem strip257Box6_checked : strip257Box6.check 15 = true := by decide +kernel

def strip257Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip257Box0, strip257Box0_checked⟩,
   ⟨strip257Box1, strip257Box1_checked⟩,
   ⟨strip257Box2, strip257Box2_checked⟩,
   ⟨strip257Box3, strip257Box3_checked⟩,
   ⟨strip257Box4, strip257Box4_checked⟩,
   ⟨strip257Box5, strip257Box5_checked⟩,
   ⟨strip257Box6, strip257Box6_checked⟩]

end Sharp.Step15.CountPlacement
