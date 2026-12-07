module

public import Step15.Cover.Strip228

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip228Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(19/70), (229/840)⟩, ⟨(-3/4), (-1/2)⟩, strip228From0.certified 0 (by decide +kernel)⟩

def strip228Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(19/70), (229/840)⟩, ⟨(-1/2), (-3/8)⟩, strip228From0.certified 1 (by decide +kernel)⟩

def strip228Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(19/70), (229/840)⟩, ⟨(-3/8), (-1/4)⟩, strip228From0.certified 2 (by decide +kernel)⟩

def strip228Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(19/70), (229/840)⟩, ⟨(-3/4), (-1/2)⟩, strip228From0.certified 3 (by decide +kernel)⟩

def strip228Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(19/70), (229/840)⟩, ⟨(-1/2), (-3/8)⟩, strip228From0.certified 4 (by decide +kernel)⟩

def strip228Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(19/70), (229/840)⟩, ⟨(-3/8), (-1/4)⟩, strip228From0.certified 5 (by decide +kernel)⟩

def strip228Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(19/70), (229/840)⟩, ⟨(-5/16), (-1/4)⟩, strip228From0.certified 6 (by decide +kernel)⟩

def strip228Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(19/70), (229/840)⟩, ⟨(-1/4), 0⟩, strip228From0.certified 7 (by decide +kernel)⟩

def strip228Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(19/70), (229/840)⟩, ⟨0, (1/8)⟩, strip228From0.certified 8 (by decide +kernel)⟩

def strip228Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(19/70), (457/1680)⟩, ⟨(1/8), (5/32)⟩, strip228From0.certified 9 (by decide +kernel)⟩

def strip228Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(19/70), (913/3360)⟩, ⟨(5/32), (11/64)⟩, strip228From0.certified 10 (by decide +kernel)⟩

def strip228Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(19/70), (365/1344)⟩, ⟨(11/64), (3/16)⟩, strip228From0.certified 11 (by decide +kernel)⟩

def strip228Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(365/1344), (913/3360)⟩, ⟨(11/64), (3/16)⟩, strip228From0.certified 12 (by decide +kernel)⟩

def strip228Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(913/3360), (457/1680)⟩, ⟨(5/32), (11/64)⟩, strip228From0.certified 13 (by decide +kernel)⟩

def strip228Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(913/3360), (87/320)⟩, ⟨(11/64), (3/16)⟩, strip228From0.certified 14 (by decide +kernel)⟩

def strip228Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(87/320), (457/1680)⟩, ⟨(11/64), (3/16)⟩, strip228From0.certified 15 (by decide +kernel)⟩

def strip228Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(457/1680), (229/840)⟩, ⟨(1/8), (5/32)⟩, strip228From16.certified 0 (by decide +kernel)⟩

def strip228Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(457/1680), (61/224)⟩, ⟨(5/32), (11/64)⟩, strip228From16.certified 1 (by decide +kernel)⟩

def strip228Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(457/1680), (1829/6720)⟩, ⟨(11/64), (3/16)⟩, strip228From16.certified 2 (by decide +kernel)⟩

def strip228Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(1829/6720), (3659/13440)⟩, ⟨(11/64), (3/16)⟩, strip228From16.certified 3 (by decide +kernel)⟩

def strip228Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(3659/13440), (61/224)⟩, ⟨(11/64), (3/16)⟩, strip228From16.certified 4 (by decide +kernel)⟩

def strip228Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(61/224), (229/840)⟩, ⟨(5/32), (11/64)⟩, strip228From16.certified 5 (by decide +kernel)⟩

def strip228Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(61/224), (523/1920)⟩, ⟨(11/64), (3/16)⟩, strip228From16.certified 6 (by decide +kernel)⟩

def strip228Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(523/1920), (1831/6720)⟩, ⟨(11/64), (3/16)⟩, strip228From16.certified 7 (by decide +kernel)⟩

def strip228Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(1831/6720), (1221/4480)⟩, ⟨(11/64), (3/16)⟩, strip228From16.certified 8 (by decide +kernel)⟩

def strip228Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(1221/4480), (229/840)⟩, ⟨(11/64), (3/16)⟩, strip228From16.certified 9 (by decide +kernel)⟩

def strip228Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(19/70), (913/3360)⟩, ⟨(-13/16), (-25/32)⟩, strip228From16.certified 10 (by decide +kernel)⟩

def strip228Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(913/3360), (457/1680)⟩, ⟨(-13/16), (-25/32)⟩, strip228From16.certified 11 (by decide +kernel)⟩

def strip228Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(19/70), (457/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip228From16.certified 12 (by decide +kernel)⟩

def strip228Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(457/1680), (61/224)⟩, ⟨(-13/16), (-25/32)⟩, strip228From16.certified 13 (by decide +kernel)⟩

def strip228Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(61/224), (229/840)⟩, ⟨(-13/16), (-25/32)⟩, strip228From16.certified 14 (by decide +kernel)⟩

def strip228Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(457/1680), (229/840)⟩, ⟨(-25/32), (-3/4)⟩, strip228From16.certified 15 (by decide +kernel)⟩

def strip228Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(6367843758269/23437500000000), (229/840)⟩, ⟨(-3/4), (-1/2)⟩, strip228From32.certified 0 (by decide +kernel)⟩

def strip228Cell33 : CountRectangle :=
  ⟨33, 4, ⟨(19/70), (229/840)⟩, ⟨(-3/8), (-1/4)⟩, strip228From32.certified 1 (by decide +kernel)⟩

def strip228Cell34 : CountRectangle :=
  ⟨34, 4, ⟨(19/70), (229/840)⟩, ⟨(-1/4), 0⟩, strip228From32.certified 2 (by decide +kernel)⟩

def strip228Cell35 : CountRectangle :=
  ⟨35, 4, ⟨(19/70), (229/840)⟩, ⟨0, (1/8)⟩, strip228From32.certified 3 (by decide +kernel)⟩

def strip228Cell36 : CountRectangle :=
  ⟨36, 4, ⟨(19/70), (457/1680)⟩, ⟨(1/8), (3/16)⟩, strip228From32.certified 4 (by decide +kernel)⟩

def strip228Cell37 : CountRectangle :=
  ⟨37, 4, ⟨(457/1680), (229/840)⟩, ⟨(1/8), (3/16)⟩, strip228From32.certified 5 (by decide +kernel)⟩

def strip228Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(19/70), (457/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip228From32.certified 6 (by decide +kernel)⟩

def strip228Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(457/1680), (229/840)⟩, ⟨(-13/16), (-3/4)⟩, strip228From32.certified 7 (by decide +kernel)⟩

def strip228Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(815149436551987/3000000000000000), (229/840)⟩, ⟨(-3/4), (-1/2)⟩, strip228From32.certified 8 (by decide +kernel)⟩

def strip228Cell41 : CountRectangle :=
  ⟨41, 4, ⟨(19/70), (229/840)⟩, ⟨(-5/16), (-1/4)⟩, strip228From32.certified 9 (by decide +kernel)⟩

def strip228Cell42 : CountRectangle :=
  ⟨42, 4, ⟨(19/70), (229/840)⟩, ⟨(-1/4), 0⟩, strip228From32.certified 10 (by decide +kernel)⟩

def strip228Cell43 : CountRectangle :=
  ⟨43, 4, ⟨(19/70), (229/840)⟩, ⟨0, (1/8)⟩, strip228From32.certified 11 (by decide +kernel)⟩

def strip228Cell44 : CountRectangle :=
  ⟨44, 4, ⟨(19/70), (457/1680)⟩, ⟨(1/8), (3/16)⟩, strip228From32.certified 12 (by decide +kernel)⟩

def strip228Cell45 : CountRectangle :=
  ⟨45, 4, ⟨(457/1680), (229/840)⟩, ⟨(1/8), (3/16)⟩, strip228From32.certified 13 (by decide +kernel)⟩

def strip228Cell46 : CountRectangle :=
  ⟨46, 4, ⟨(19/70), (913/3360)⟩, ⟨(3/16), (13/64)⟩, strip228From32.certified 14 (by decide +kernel)⟩

def strip228Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(19/70), (913/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip228From32.certified 15 (by decide +kernel)⟩

def strip228Cell48 : CountRectangle :=
  ⟨48, 4, ⟨(913/3360), (457/1680)⟩, ⟨(3/16), (13/64)⟩, strip228From48.certified 0 (by decide +kernel)⟩

def strip228Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(913/3360), (457/1680)⟩, ⟨(-51/64), (-25/32)⟩, strip228From48.certified 1 (by decide +kernel)⟩

def strip228Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(19/70), (457/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip228From48.certified 2 (by decide +kernel)⟩

def strip228Cell51 : CountRectangle :=
  ⟨51, 4, ⟨(457/1680), (61/224)⟩, ⟨(3/16), (13/64)⟩, strip228From48.certified 3 (by decide +kernel)⟩

def strip228Cell52 : CountRectangle :=
  ⟨52, 5, ⟨(457/1680), (61/224)⟩, ⟨(-51/64), (-25/32)⟩, strip228From48.certified 4 (by decide +kernel)⟩

def strip228Cell53 : CountRectangle :=
  ⟨53, 4, ⟨(61/224), (229/840)⟩, ⟨(3/16), (13/64)⟩, strip228From48.certified 5 (by decide +kernel)⟩

def strip228Cell54 : CountRectangle :=
  ⟨54, 5, ⟨(61/224), (229/840)⟩, ⟨(-51/64), (-25/32)⟩, strip228From48.certified 6 (by decide +kernel)⟩

def strip228Cell55 : CountRectangle :=
  ⟨55, 5, ⟨(457/1680), (229/840)⟩, ⟨(-25/32), (-3/4)⟩, strip228From48.certified 7 (by decide +kernel)⟩

def strip228Cell56 : CountRectangle :=
  ⟨56, 5, ⟨(815040862248289/3000000000000000), (229/840)⟩, ⟨(-3/4), (-1/2)⟩, strip228From48.certified 8 (by decide +kernel)⟩

def strip228Cell57 : CountRectangle :=
  ⟨57, 5, ⟨(19/70), (510263653797923/1875000000000000)⟩, ⟨(-25/32), (-3/4)⟩, strip228From48.certified 9 (by decide +kernel)⟩

def strip228Cell58 : CountRectangle :=
  ⟨58, 5, ⟨(19/70), (229/840)⟩, ⟨(-3/4), (-1/2)⟩, strip228From48.certified 10 (by decide +kernel)⟩

def strip228Cell59 : CountRectangle :=
  ⟨59, 5, ⟨(19/70), (229/840)⟩, ⟨(-1/2), 0⟩, strip228From48.certified 11 (by decide +kernel)⟩

def strip228Cell60 : CountRectangle :=
  ⟨60, 5, ⟨(19/70), (7134345576585461/26250000000000000)⟩, ⟨(-25/32), (-3/4)⟩, strip228From48.certified 12 (by decide +kernel)⟩

def strip228Cell61 : CountRectangle :=
  ⟨61, 5, ⟨(7134345576585461/26250000000000000), (510263653797923/1875000000000000)⟩, ⟨(-25/32), (-3/4)⟩, strip228From48.certified 13 (by decide +kernel)⟩

def strip228Cell62 : CountRectangle :=
  ⟨62, 5, ⟨(19/70), (229/840)⟩, ⟨(-3/4), (-5/8)⟩, strip228From48.certified 14 (by decide +kernel)⟩

def strip228Cell63 : CountRectangle :=
  ⟨63, 5, ⟨(19/70), (229/840)⟩, ⟨(-5/8), (-1/2)⟩, strip228From48.certified 15 (by decide +kernel)⟩

def strip228Cell64 : CountRectangle :=
  ⟨64, 5, ⟨(19/70), (229/840)⟩, ⟨(-1/2), 0⟩, strip228From64.certified 0 (by decide +kernel)⟩

def strip228Box0 : CountCover :=
  ⟨⟨⟨(19/70), (229/840)⟩, ⟨(-21411/12500), (-80761/100000)⟩, (5577/25000), (10819/12500), (28281/50000), (42451/50000), (5577/25000), (14163/100000), (74902383096145376569211173006154460285535828071/56492856987636159910100364467023186300000000000), ⟨(1111741601/2500000000), (288564539/625000000)⟩, ⟨(-6178455344529/7812500000000), (-89785363438361/250000000000000)⟩⟩,
   [⟨⟨(19/70), (229/840)⟩, [strip228Cell0, strip228Cell1, strip228Cell2]⟩]⟩

theorem strip228Box0_checked : strip228Box0.check 15 = true := by decide +kernel

def strip228Box1 : CountCover :=
  ⟨⟨⟨(19/70), (229/840)⟩, ⟨(-34409/20000), (-80761/100000)⟩, (5487/25000), (86953/100000), (53839/100000), (3259/4000), (5487/25000), (13231/100000), (8173171460503464366927260033541723985285969870905839598472103/6186874843808464572626278295730250427836398622255200000000000), ⟨(1111741601/2500000000), (230721641/500000000)⟩, ⟨(-7938900945169/10000000000000), (-89785363438361/250000000000000)⟩⟩,
   [⟨⟨(19/70), (229/840)⟩, [strip228Cell3, strip228Cell4, strip228Cell5]⟩]⟩

theorem strip228Box1_checked : strip228Box1.check 15 = true := by decide +kernel

def strip228Box2 : CountCover :=
  ⟨⟨⟨(19/70), (229/840)⟩, ⟨(-40381/50000), (7551/20000)⟩, (23277/100000), (2147/2500), (55973/100000), (411/500), (23277/100000), (14773/100000), (149146068300553486126555315677984007313241386409/112599642612877156331123162277400111400000000000), ⟨(1111741601/2500000000), (36125181/78125000)⟩, ⟨(-1458770933961/3906250000000), (272781241731/1562500000000)⟩⟩,
   [⟨⟨(19/70), (365/1344)⟩, [strip228Cell6, strip228Cell7, strip228Cell8, strip228Cell9, strip228Cell10, strip228Cell11, strip228Cell26, strip228Cell28]⟩,
    ⟨⟨(365/1344), (6367843758269/23437500000000)⟩, [strip228Cell6, strip228Cell7, strip228Cell8, strip228Cell9, strip228Cell10, strip228Cell12, strip228Cell26, strip228Cell28]⟩,
    ⟨⟨(6367843758269/23437500000000), (913/3360)⟩, [strip228Cell6, strip228Cell7, strip228Cell8, strip228Cell9, strip228Cell10, strip228Cell12, strip228Cell26, strip228Cell28, strip228Cell32]⟩,
    ⟨⟨(913/3360), (87/320)⟩, [strip228Cell6, strip228Cell7, strip228Cell8, strip228Cell9, strip228Cell13, strip228Cell14, strip228Cell27, strip228Cell28, strip228Cell32]⟩,
    ⟨⟨(87/320), (457/1680)⟩, [strip228Cell6, strip228Cell7, strip228Cell8, strip228Cell9, strip228Cell13, strip228Cell15, strip228Cell27, strip228Cell28, strip228Cell32]⟩,
    ⟨⟨(457/1680), (1829/6720)⟩, [strip228Cell6, strip228Cell7, strip228Cell8, strip228Cell16, strip228Cell17, strip228Cell18, strip228Cell29, strip228Cell31, strip228Cell32]⟩,
    ⟨⟨(1829/6720), (3659/13440)⟩, [strip228Cell6, strip228Cell7, strip228Cell8, strip228Cell16, strip228Cell17, strip228Cell19, strip228Cell29, strip228Cell31, strip228Cell32]⟩,
    ⟨⟨(3659/13440), (61/224)⟩, [strip228Cell6, strip228Cell7, strip228Cell8, strip228Cell16, strip228Cell17, strip228Cell20, strip228Cell29, strip228Cell31, strip228Cell32]⟩,
    ⟨⟨(61/224), (523/1920)⟩, [strip228Cell6, strip228Cell7, strip228Cell8, strip228Cell16, strip228Cell21, strip228Cell22, strip228Cell30, strip228Cell31, strip228Cell32]⟩,
    ⟨⟨(523/1920), (1831/6720)⟩, [strip228Cell6, strip228Cell7, strip228Cell8, strip228Cell16, strip228Cell21, strip228Cell23, strip228Cell30, strip228Cell31, strip228Cell32]⟩,
    ⟨⟨(1831/6720), (1221/4480)⟩, [strip228Cell6, strip228Cell7, strip228Cell8, strip228Cell16, strip228Cell21, strip228Cell24, strip228Cell30, strip228Cell31, strip228Cell32]⟩,
    ⟨⟨(1221/4480), (229/840)⟩, [strip228Cell6, strip228Cell7, strip228Cell8, strip228Cell16, strip228Cell21, strip228Cell25, strip228Cell30, strip228Cell31, strip228Cell32]⟩]⟩

theorem strip228Box2_checked : strip228Box2.check 15 = true := by decide +kernel

def strip228Box3 : CountCover :=
  ⟨⟨⟨(19/70), (229/840)⟩, ⟨(-40381/50000), (7551/20000)⟩, (5519/25000), (17343/20000), (13269/25000), (78161/100000), (5519/25000), (13727/100000), (17616017549454957893659868882654670118752398914037900555347/13288433446742098336836586834872529060797798509160000000000), ⟨(1111741601/2500000000), (4615357363/10000000000)⟩, ⟨(-186372745675303/500000000000000), (34850563448013/200000000000000)⟩⟩,
   [⟨⟨(19/70), (815149436551987/3000000000000000)⟩, [strip228Cell33, strip228Cell34, strip228Cell35, strip228Cell36, strip228Cell38]⟩,
    ⟨⟨(815149436551987/3000000000000000), (457/1680)⟩, [strip228Cell33, strip228Cell34, strip228Cell35, strip228Cell36, strip228Cell38, strip228Cell40]⟩,
    ⟨⟨(457/1680), (229/840)⟩, [strip228Cell33, strip228Cell34, strip228Cell35, strip228Cell37, strip228Cell39, strip228Cell40]⟩]⟩

theorem strip228Box3_checked : strip228Box3.check 15 = true := by decide +kernel

def strip228Box4 : CountCover :=
  ⟨⟨⟨(19/70), (229/840)⟩, ⟨(-40381/50000), (7551/20000)⟩, (2407/10000), (43127/50000), (46309/100000), (79261/100000), (2407/10000), (3527/25000), (12961/9600), ⟨(1111741601/2500000000), (4629736161/10000000000)⟩, ⟨(-186953375917341/500000000000000), (34959137751711/200000000000000)⟩⟩,
   [⟨⟨(19/70), (815040862248289/3000000000000000)⟩, [strip228Cell41, strip228Cell42, strip228Cell43, strip228Cell44, strip228Cell46, strip228Cell47, strip228Cell50]⟩,
    ⟨⟨(815040862248289/3000000000000000), (913/3360)⟩, [strip228Cell41, strip228Cell42, strip228Cell43, strip228Cell44, strip228Cell46, strip228Cell47, strip228Cell50, strip228Cell56]⟩,
    ⟨⟨(913/3360), (457/1680)⟩, [strip228Cell41, strip228Cell42, strip228Cell43, strip228Cell44, strip228Cell48, strip228Cell49, strip228Cell50, strip228Cell56]⟩,
    ⟨⟨(457/1680), (61/224)⟩, [strip228Cell41, strip228Cell42, strip228Cell43, strip228Cell45, strip228Cell51, strip228Cell52, strip228Cell55, strip228Cell56]⟩,
    ⟨⟨(61/224), (229/840)⟩, [strip228Cell41, strip228Cell42, strip228Cell43, strip228Cell45, strip228Cell53, strip228Cell54, strip228Cell55, strip228Cell56]⟩]⟩

theorem strip228Box4_checked : strip228Box4.check 15 = true := by decide +kernel

def strip228Box5 : CountCover :=
  ⟨⟨⟨(19/70), (229/840)⟩, ⟨(18877/50000), (15627/10000)⟩, (23277/100000), (2147/2500), (1421/2500), (84689/100000), (23277/100000), (7419/50000), (149146068300553486126555315677984007313241386409/112599642612877156331123162277400111400000000000), ⟨(1111741601/2500000000), (36125181/78125000)⟩, ⟨(20986346202077/125000000000000), (564528203487/781250000000)⟩⟩,
   [⟨⟨(19/70), (510263653797923/1875000000000000)⟩, [strip228Cell57, strip228Cell58, strip228Cell59]⟩,
    ⟨⟨(510263653797923/1875000000000000), (229/840)⟩, [strip228Cell58, strip228Cell59]⟩]⟩

theorem strip228Box5_checked : strip228Box5.check 15 = true := by decide +kernel

def strip228Box6 : CountCover :=
  ⟨⟨⟨(19/70), (229/840)⟩, ⟨(18877/50000), (15627/10000)⟩, (12561/50000), (84749/100000), (27577/50000), (81881/100000), (12561/50000), (15391/100000), (10147702267254165667349141816495528545506522575087/7710630120611086025285044822751724711300000000000), ⟨(1111741601/2500000000), (4637304201/10000000000)⟩, ⟨(20986346202077/125000000000000), (72467152749027/100000000000000)⟩⟩,
   [⟨⟨(19/70), (7134345576585461/26250000000000000)⟩, [strip228Cell60, strip228Cell62, strip228Cell63, strip228Cell64]⟩,
    ⟨⟨(7134345576585461/26250000000000000), (510263653797923/1875000000000000)⟩, [strip228Cell61, strip228Cell62, strip228Cell63, strip228Cell64]⟩,
    ⟨⟨(510263653797923/1875000000000000), (229/840)⟩, [strip228Cell62, strip228Cell63, strip228Cell64]⟩]⟩

theorem strip228Box6_checked : strip228Box6.check 15 = true := by decide +kernel

def strip228Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip228Box0, strip228Box0_checked⟩,
   ⟨strip228Box1, strip228Box1_checked⟩,
   ⟨strip228Box2, strip228Box2_checked⟩,
   ⟨strip228Box3, strip228Box3_checked⟩,
   ⟨strip228Box4, strip228Box4_checked⟩,
   ⟨strip228Box5, strip228Box5_checked⟩,
   ⟨strip228Box6, strip228Box6_checked⟩]

end Sharp.Step15.CountPlacement
