module

public import Seventeen.Cover.Strip276

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip276Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(23/70), (277/840)⟩, ⟨(-1/2), 0⟩, strip276From0.certified 0 (by decide +kernel)⟩

def strip276Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(23/70), (79/240)⟩, ⟨0, (1/16)⟩, strip276From0.certified 1 (by decide +kernel)⟩

def strip276Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(79/240), (277/840)⟩, ⟨0, (1/16)⟩, strip276From0.certified 2 (by decide +kernel)⟩

def strip276Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(23/70), (221/672)⟩, ⟨(1/16), (3/32)⟩, strip276From0.certified 3 (by decide +kernel)⟩

def strip276Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(221/672), (79/240)⟩, ⟨(1/16), (3/32)⟩, strip276From0.certified 4 (by decide +kernel)⟩

def strip276Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(23/70), (221/672)⟩, ⟨(3/32), (7/64)⟩, strip276From0.certified 5 (by decide +kernel)⟩

def strip276Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(23/70), (2209/6720)⟩, ⟨(7/64), (1/8)⟩, strip276From0.certified 6 (by decide +kernel)⟩

def strip276Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(2209/6720), (221/672)⟩, ⟨(7/64), (1/8)⟩, strip276From0.certified 7 (by decide +kernel)⟩

def strip276Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(221/672), (79/240)⟩, ⟨(3/32), (7/64)⟩, strip276From0.certified 8 (by decide +kernel)⟩

def strip276Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(221/672), (737/2240)⟩, ⟨(7/64), (1/8)⟩, strip276From0.certified 9 (by decide +kernel)⟩

def strip276Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(737/2240), (79/240)⟩, ⟨(7/64), (1/8)⟩, strip276From0.certified 10 (by decide +kernel)⟩

def strip276Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(79/240), (369/1120)⟩, ⟨(1/16), (3/32)⟩, strip276From0.certified 11 (by decide +kernel)⟩

def strip276Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(369/1120), (277/840)⟩, ⟨(1/16), (3/32)⟩, strip276From0.certified 12 (by decide +kernel)⟩

def strip276Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(79/240), (369/1120)⟩, ⟨(3/32), (7/64)⟩, strip276From0.certified 13 (by decide +kernel)⟩

def strip276Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(79/240), (2213/6720)⟩, ⟨(7/64), (1/8)⟩, strip276From0.certified 14 (by decide +kernel)⟩

def strip276Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(2213/6720), (369/1120)⟩, ⟨(7/64), (1/8)⟩, strip276From0.certified 15 (by decide +kernel)⟩

def strip276Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(369/1120), (277/840)⟩, ⟨(3/32), (7/64)⟩, strip276From16.certified 0 (by decide +kernel)⟩

def strip276Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(369/1120), (443/1344)⟩, ⟨(7/64), (1/8)⟩, strip276From16.certified 1 (by decide +kernel)⟩

def strip276Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(443/1344), (277/840)⟩, ⟨(7/64), (1/8)⟩, strip276From16.certified 2 (by decide +kernel)⟩

def strip276Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(23/70), (2209/6720)⟩, ⟨(1/8), (9/64)⟩, strip276From16.certified 3 (by decide +kernel)⟩

def strip276Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(2209/6720), (221/672)⟩, ⟨(1/8), (9/64)⟩, strip276From16.certified 4 (by decide +kernel)⟩

def strip276Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(23/70), (2209/6720)⟩, ⟨(9/64), (5/32)⟩, strip276From16.certified 5 (by decide +kernel)⟩

def strip276Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(2209/6720), (221/672)⟩, ⟨(9/64), (5/32)⟩, strip276From16.certified 6 (by decide +kernel)⟩

def strip276Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(221/672), (737/2240)⟩, ⟨(1/8), (9/64)⟩, strip276From16.certified 7 (by decide +kernel)⟩

def strip276Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(737/2240), (79/240)⟩, ⟨(1/8), (9/64)⟩, strip276From16.certified 8 (by decide +kernel)⟩

def strip276Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(221/672), (737/2240)⟩, ⟨(9/64), (5/32)⟩, strip276From16.certified 9 (by decide +kernel)⟩

def strip276Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(737/2240), (79/240)⟩, ⟨(9/64), (5/32)⟩, strip276From16.certified 10 (by decide +kernel)⟩

def strip276Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(23/70), (631/1920)⟩, ⟨(5/32), (11/64)⟩, strip276From16.certified 11 (by decide +kernel)⟩

def strip276Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(631/1920), (2209/6720)⟩, ⟨(5/32), (11/64)⟩, strip276From16.certified 12 (by decide +kernel)⟩

def strip276Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(2209/6720), (1473/4480)⟩, ⟨(5/32), (11/64)⟩, strip276From16.certified 13 (by decide +kernel)⟩

def strip276Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(1473/4480), (221/672)⟩, ⟨(5/32), (11/64)⟩, strip276From16.certified 14 (by decide +kernel)⟩

def strip276Cell31 : CountRectangle :=
  ⟨31, 6, ⟨(23/70), (2209/6720)⟩, ⟨(-53/64), (-13/16)⟩, strip276From16.certified 15 (by decide +kernel)⟩

def strip276Cell32 : CountRectangle :=
  ⟨32, 6, ⟨(2209/6720), (221/672)⟩, ⟨(-53/64), (-13/16)⟩, strip276From32.certified 0 (by decide +kernel)⟩

def strip276Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(221/672), (4421/13440)⟩, ⟨(5/32), (11/64)⟩, strip276From32.certified 1 (by decide +kernel)⟩

def strip276Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(4421/13440), (737/2240)⟩, ⟨(5/32), (11/64)⟩, strip276From32.certified 2 (by decide +kernel)⟩

def strip276Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(737/2240), (4423/13440)⟩, ⟨(5/32), (11/64)⟩, strip276From32.certified 3 (by decide +kernel)⟩

def strip276Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(4423/13440), (79/240)⟩, ⟨(5/32), (11/64)⟩, strip276From32.certified 4 (by decide +kernel)⟩

def strip276Cell37 : CountRectangle :=
  ⟨37, 6, ⟨(221/672), (737/2240)⟩, ⟨(-53/64), (-13/16)⟩, strip276From32.certified 5 (by decide +kernel)⟩

def strip276Cell38 : CountRectangle :=
  ⟨38, 6, ⟨(737/2240), (79/240)⟩, ⟨(-53/64), (-13/16)⟩, strip276From32.certified 6 (by decide +kernel)⟩

def strip276Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(79/240), (2213/6720)⟩, ⟨(1/8), (9/64)⟩, strip276From32.certified 7 (by decide +kernel)⟩

def strip276Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(2213/6720), (369/1120)⟩, ⟨(1/8), (9/64)⟩, strip276From32.certified 8 (by decide +kernel)⟩

def strip276Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(79/240), (2213/6720)⟩, ⟨(9/64), (5/32)⟩, strip276From32.certified 9 (by decide +kernel)⟩

def strip276Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(2213/6720), (369/1120)⟩, ⟨(9/64), (5/32)⟩, strip276From32.certified 10 (by decide +kernel)⟩

def strip276Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(369/1120), (443/1344)⟩, ⟨(1/8), (9/64)⟩, strip276From32.certified 11 (by decide +kernel)⟩

def strip276Cell44 : CountRectangle :=
  ⟨44, 5, ⟨(443/1344), (277/840)⟩, ⟨(1/8), (9/64)⟩, strip276From32.certified 12 (by decide +kernel)⟩

def strip276Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(369/1120), (443/1344)⟩, ⟨(9/64), (5/32)⟩, strip276From32.certified 13 (by decide +kernel)⟩

def strip276Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(443/1344), (277/840)⟩, ⟨(9/64), (5/32)⟩, strip276From32.certified 14 (by decide +kernel)⟩

def strip276Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(79/240), (295/896)⟩, ⟨(5/32), (11/64)⟩, strip276From32.certified 15 (by decide +kernel)⟩

def strip276Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(295/896), (2213/6720)⟩, ⟨(5/32), (11/64)⟩, strip276From48.certified 0 (by decide +kernel)⟩

def strip276Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(2213/6720), (4427/13440)⟩, ⟨(5/32), (11/64)⟩, strip276From48.certified 1 (by decide +kernel)⟩

def strip276Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(4427/13440), (369/1120)⟩, ⟨(5/32), (11/64)⟩, strip276From48.certified 2 (by decide +kernel)⟩

def strip276Cell51 : CountRectangle :=
  ⟨51, 6, ⟨(79/240), (2213/6720)⟩, ⟨(-53/64), (-13/16)⟩, strip276From48.certified 3 (by decide +kernel)⟩

def strip276Cell52 : CountRectangle :=
  ⟨52, 6, ⟨(2213/6720), (369/1120)⟩, ⟨(-53/64), (-13/16)⟩, strip276From48.certified 4 (by decide +kernel)⟩

def strip276Cell53 : CountRectangle :=
  ⟨53, 5, ⟨(369/1120), (4429/13440)⟩, ⟨(5/32), (11/64)⟩, strip276From48.certified 5 (by decide +kernel)⟩

def strip276Cell54 : CountRectangle :=
  ⟨54, 5, ⟨(4429/13440), (443/1344)⟩, ⟨(5/32), (11/64)⟩, strip276From48.certified 6 (by decide +kernel)⟩

def strip276Cell55 : CountRectangle :=
  ⟨55, 5, ⟨(443/1344), (211/640)⟩, ⟨(5/32), (11/64)⟩, strip276From48.certified 7 (by decide +kernel)⟩

def strip276Cell56 : CountRectangle :=
  ⟨56, 5, ⟨(211/640), (277/840)⟩, ⟨(5/32), (11/64)⟩, strip276From48.certified 8 (by decide +kernel)⟩

def strip276Cell57 : CountRectangle :=
  ⟨57, 6, ⟨(369/1120), (443/1344)⟩, ⟨(-53/64), (-13/16)⟩, strip276From48.certified 9 (by decide +kernel)⟩

def strip276Cell58 : CountRectangle :=
  ⟨58, 6, ⟨(443/1344), (277/840)⟩, ⟨(-53/64), (-13/16)⟩, strip276From48.certified 10 (by decide +kernel)⟩

def strip276Cell59 : CountRectangle :=
  ⟨59, 6, ⟨(23/70), (79/240)⟩, ⟨(-13/16), (-25/32)⟩, strip276From48.certified 11 (by decide +kernel)⟩

def strip276Cell60 : CountRectangle :=
  ⟨60, 6, ⟨(23/70), (79/240)⟩, ⟨(-25/32), (-3/4)⟩, strip276From48.certified 12 (by decide +kernel)⟩

def strip276Cell61 : CountRectangle :=
  ⟨61, 6, ⟨(79/240), (277/840)⟩, ⟨(-13/16), (-25/32)⟩, strip276From48.certified 13 (by decide +kernel)⟩

def strip276Cell62 : CountRectangle :=
  ⟨62, 6, ⟨(79/240), (277/840)⟩, ⟨(-25/32), (-3/4)⟩, strip276From48.certified 14 (by decide +kernel)⟩

def strip276Cell63 : CountRectangle :=
  ⟨63, 6, ⟨(1400384402745447/4250000000000000), (277/840)⟩, ⟨(-3/4), (-1/2)⟩, strip276From48.certified 15 (by decide +kernel)⟩

def strip276Cell64 : CountRectangle :=
  ⟨64, 6, ⟨(23/70), (79/240)⟩, ⟨(-25/32), (-3/4)⟩, strip276From64.certified 0 (by decide +kernel)⟩

def strip276Cell65 : CountRectangle :=
  ⟨65, 6, ⟨(79/240), (277/840)⟩, ⟨(-25/32), (-3/4)⟩, strip276From64.certified 1 (by decide +kernel)⟩

def strip276Cell66 : CountRectangle :=
  ⟨66, 6, ⟨(23/70), (277/840)⟩, ⟨(-3/4), (-1/2)⟩, strip276From64.certified 2 (by decide +kernel)⟩

def strip276Cell67 : CountRectangle :=
  ⟨67, 6, ⟨(23/70), (277/840)⟩, ⟨(-1/2), 0⟩, strip276From64.certified 3 (by decide +kernel)⟩

def strip276Cell68 : CountRectangle :=
  ⟨68, 6, ⟨(23/70), (277/840)⟩, ⟨(-1/2), 0⟩, strip276From64.certified 4 (by decide +kernel)⟩

def strip276Cell69 : CountRectangle :=
  ⟨69, 6, ⟨(23/70), (277/840)⟩, ⟨0, (1/2)⟩, strip276From64.certified 5 (by decide +kernel)⟩

def strip276Box0 : CountCover :=
  ⟨⟨⟨(23/70), (277/840)⟩, ⟨(-91249/50000), (-18711/25000)⟩, (8757/50000), (44983/50000), (43613/100000), (66271/100000), (8757/50000), (13269/100000), (664626827569/560000000000), ⟨(4696937777/10000000000), (4809587757/10000000000)⟩, ⟨(-438870073238493/500000000000000), (-87884402745447/250000000000000)⟩⟩,
   [⟨⟨(23/70), (631/1920)⟩, [strip276Cell0, strip276Cell1, strip276Cell3, strip276Cell5, strip276Cell6, strip276Cell19, strip276Cell21, strip276Cell27, strip276Cell31, strip276Cell59, strip276Cell60]⟩,
    ⟨⟨(631/1920), (2209/6720)⟩, [strip276Cell0, strip276Cell1, strip276Cell3, strip276Cell5, strip276Cell6, strip276Cell19, strip276Cell21, strip276Cell28, strip276Cell31, strip276Cell59, strip276Cell60]⟩,
    ⟨⟨(2209/6720), (1473/4480)⟩, [strip276Cell0, strip276Cell1, strip276Cell3, strip276Cell5, strip276Cell7, strip276Cell20, strip276Cell22, strip276Cell29, strip276Cell32, strip276Cell59, strip276Cell60]⟩,
    ⟨⟨(1473/4480), (221/672)⟩, [strip276Cell0, strip276Cell1, strip276Cell3, strip276Cell5, strip276Cell7, strip276Cell20, strip276Cell22, strip276Cell30, strip276Cell32, strip276Cell59, strip276Cell60]⟩,
    ⟨⟨(221/672), (4421/13440)⟩, [strip276Cell0, strip276Cell1, strip276Cell4, strip276Cell8, strip276Cell9, strip276Cell23, strip276Cell25, strip276Cell33, strip276Cell37, strip276Cell59, strip276Cell60]⟩,
    ⟨⟨(4421/13440), (737/2240)⟩, [strip276Cell0, strip276Cell1, strip276Cell4, strip276Cell8, strip276Cell9, strip276Cell23, strip276Cell25, strip276Cell34, strip276Cell37, strip276Cell59, strip276Cell60]⟩,
    ⟨⟨(737/2240), (4423/13440)⟩, [strip276Cell0, strip276Cell1, strip276Cell4, strip276Cell8, strip276Cell10, strip276Cell24, strip276Cell26, strip276Cell35, strip276Cell38, strip276Cell59, strip276Cell60]⟩,
    ⟨⟨(4423/13440), (79/240)⟩, [strip276Cell0, strip276Cell1, strip276Cell4, strip276Cell8, strip276Cell10, strip276Cell24, strip276Cell26, strip276Cell36, strip276Cell38, strip276Cell59, strip276Cell60]⟩,
    ⟨⟨(79/240), (295/896)⟩, [strip276Cell0, strip276Cell2, strip276Cell11, strip276Cell13, strip276Cell14, strip276Cell39, strip276Cell41, strip276Cell47, strip276Cell51, strip276Cell61, strip276Cell62]⟩,
    ⟨⟨(295/896), (2213/6720)⟩, [strip276Cell0, strip276Cell2, strip276Cell11, strip276Cell13, strip276Cell14, strip276Cell39, strip276Cell41, strip276Cell48, strip276Cell51, strip276Cell61, strip276Cell62]⟩,
    ⟨⟨(2213/6720), (4427/13440)⟩, [strip276Cell0, strip276Cell2, strip276Cell11, strip276Cell13, strip276Cell15, strip276Cell40, strip276Cell42, strip276Cell49, strip276Cell52, strip276Cell61, strip276Cell62]⟩,
    ⟨⟨(4427/13440), (369/1120)⟩, [strip276Cell0, strip276Cell2, strip276Cell11, strip276Cell13, strip276Cell15, strip276Cell40, strip276Cell42, strip276Cell50, strip276Cell52, strip276Cell61, strip276Cell62]⟩,
    ⟨⟨(369/1120), (1400384402745447/4250000000000000)⟩, [strip276Cell0, strip276Cell2, strip276Cell12, strip276Cell16, strip276Cell17, strip276Cell43, strip276Cell45, strip276Cell53, strip276Cell57, strip276Cell61, strip276Cell62]⟩,
    ⟨⟨(1400384402745447/4250000000000000), (4429/13440)⟩, [strip276Cell0, strip276Cell2, strip276Cell12, strip276Cell16, strip276Cell17, strip276Cell43, strip276Cell45, strip276Cell53, strip276Cell57, strip276Cell61, strip276Cell62, strip276Cell63]⟩,
    ⟨⟨(4429/13440), (443/1344)⟩, [strip276Cell0, strip276Cell2, strip276Cell12, strip276Cell16, strip276Cell17, strip276Cell43, strip276Cell45, strip276Cell54, strip276Cell57, strip276Cell61, strip276Cell62, strip276Cell63]⟩,
    ⟨⟨(443/1344), (211/640)⟩, [strip276Cell0, strip276Cell2, strip276Cell12, strip276Cell16, strip276Cell18, strip276Cell44, strip276Cell46, strip276Cell55, strip276Cell58, strip276Cell61, strip276Cell62, strip276Cell63]⟩,
    ⟨⟨(211/640), (277/840)⟩, [strip276Cell0, strip276Cell2, strip276Cell12, strip276Cell16, strip276Cell18, strip276Cell44, strip276Cell46, strip276Cell56, strip276Cell58, strip276Cell61, strip276Cell62, strip276Cell63]⟩]⟩

theorem strip276Box0_checked : strip276Box0.check 17 = true := by decide +kernel

def strip276Box1 : CountCover :=
  ⟨⟨⟨(23/70), (277/840)⟩, ⟨(-14969/20000), (4499/12500)⟩, (4583/25000), (89423/100000), (43111/100000), (32813/50000), (4583/25000), (13881/100000), (664626827569/560000000000), ⟨(4696937777/10000000000), (4814587421/10000000000)⟩, ⟨(-72069559104949/200000000000000), (21660828807079/125000000000000)⟩⟩,
   [⟨⟨(23/70), (79/240)⟩, [strip276Cell64, strip276Cell66, strip276Cell67]⟩,
    ⟨⟨(79/240), (277/840)⟩, [strip276Cell65, strip276Cell66, strip276Cell67]⟩]⟩

theorem strip276Box1_checked : strip276Box1.check 17 = true := by decide +kernel

def strip276Box2 : CountCover :=
  ⟨⟨⟨(23/70), (277/840)⟩, ⟨(35991/100000), (61309/50000)⟩, (11397/100000), (93529/100000), (773/2000), (61031/100000), (11397/100000), (1749/20000), (664626827569/560000000000), ⟨(4696937777/10000000000), (596504281/1250000000)⟩, ⟨(169047487532007/1000000000000000), (36571080963829/62500000000000)⟩⟩,
   [⟨⟨(23/70), (277/840)⟩, [strip276Cell68, strip276Cell69]⟩]⟩

theorem strip276Box2_checked : strip276Box2.check 17 = true := by decide +kernel

def strip276Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip276Box0, strip276Box0_checked⟩,
   ⟨strip276Box1, strip276Box1_checked⟩,
   ⟨strip276Box2, strip276Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
