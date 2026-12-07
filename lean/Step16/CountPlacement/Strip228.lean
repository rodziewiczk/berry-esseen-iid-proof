module

public import Step16.Cover.Strip228

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip228Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(19/70), (229/840)⟩, ⟨(-1/2), (-3/8)⟩, strip228From0.certified 0 (by decide +kernel)⟩

def strip228Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(19/70), (229/840)⟩, ⟨(-3/8), (-5/16)⟩, strip228From0.certified 1 (by decide +kernel)⟩

def strip228Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(19/70), (229/840)⟩, ⟨(-5/16), (-1/4)⟩, strip228From0.certified 2 (by decide +kernel)⟩

def strip228Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(19/70), (229/840)⟩, ⟨(-1/4), 0⟩, strip228From0.certified 3 (by decide +kernel)⟩

def strip228Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(1089287303201113/4000000000000000), (229/840)⟩, ⟨0, (1/16)⟩, strip228From0.certified 4 (by decide +kernel)⟩

def strip228Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(19/70), (229/840)⟩, ⟨(-1/2), 0⟩, strip228From0.certified 5 (by decide +kernel)⟩

def strip228Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(19/70), (229/840)⟩, ⟨0, (1/4)⟩, strip228From0.certified 6 (by decide +kernel)⟩

def strip228Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(19/70), (229/840)⟩, ⟨(1/4), (1/2)⟩, strip228From0.certified 7 (by decide +kernel)⟩

def strip228Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(1086176307824127/4000000000000000), (229/840)⟩, ⟨(-1/2), 0⟩, strip228From0.certified 8 (by decide +kernel)⟩

def strip228Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(19/70), (229/840)⟩, ⟨(-1/4), 0⟩, strip228From0.certified 9 (by decide +kernel)⟩

def strip228Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(19/70), (229/840)⟩, ⟨0, (1/8)⟩, strip228From0.certified 10 (by decide +kernel)⟩

def strip228Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(19/70), (457/1680)⟩, ⟨(1/8), (3/16)⟩, strip228From0.certified 11 (by decide +kernel)⟩

def strip228Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(457/1680), (229/840)⟩, ⟨(1/8), (3/16)⟩, strip228From0.certified 12 (by decide +kernel)⟩

def strip228Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(19/70), (457/1680)⟩, ⟨(-13/16), (-25/32)⟩, strip228From0.certified 13 (by decide +kernel)⟩

def strip228Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(19/70), (457/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip228From0.certified 14 (by decide +kernel)⟩

def strip228Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(457/1680), (61/224)⟩, ⟨(-13/16), (-25/32)⟩, strip228From0.certified 15 (by decide +kernel)⟩

def strip228Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(61/224), (229/840)⟩, ⟨(-13/16), (-25/32)⟩, strip228From16.certified 0 (by decide +kernel)⟩

def strip228Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(457/1680), (229/840)⟩, ⟨(-25/32), (-3/4)⟩, strip228From16.certified 1 (by decide +kernel)⟩

def strip228Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(19/70), (229/840)⟩, ⟨(-3/4), (-1/2)⟩, strip228From16.certified 2 (by decide +kernel)⟩

def strip228Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(271462989083449/1000000000000000), (229/840)⟩, ⟨(-1/2), 0⟩, strip228From16.certified 3 (by decide +kernel)⟩

def strip228Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(19/70), (229/840)⟩, ⟨(-1/2), 0⟩, strip228From16.certified 4 (by decide +kernel)⟩

def strip228Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(19/70), (229/840)⟩, ⟨0, (1/8)⟩, strip228From16.certified 5 (by decide +kernel)⟩

def strip228Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(19/70), (229/840)⟩, ⟨(1/8), (3/16)⟩, strip228From16.certified 6 (by decide +kernel)⟩

def strip228Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(19/70), (457/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip228From16.certified 7 (by decide +kernel)⟩

def strip228Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(457/1680), (229/840)⟩, ⟨(-13/16), (-3/4)⟩, strip228From16.certified 8 (by decide +kernel)⟩

def strip228Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(19/70), (229/840)⟩, ⟨(-3/4), (-1/2)⟩, strip228From16.certified 9 (by decide +kernel)⟩

def strip228Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(2171752132441227/8000000000000000), (229/840)⟩, ⟨(-1/2), 0⟩, strip228From16.certified 10 (by decide +kernel)⟩

def strip228Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(19/70), (1087115181462723/4000000000000000)⟩, ⟨(-5/8), (-1/2)⟩, strip228From16.certified 11 (by decide +kernel)⟩

def strip228Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(19/70), (229/840)⟩, ⟨(-1/2), (-1/4)⟩, strip228From16.certified 12 (by decide +kernel)⟩

def strip228Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(19/70), (229/840)⟩, ⟨(-1/4), 0⟩, strip228From16.certified 13 (by decide +kernel)⟩

def strip228Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(19/70), (229/840)⟩, ⟨0, (1/2)⟩, strip228From16.certified 14 (by decide +kernel)⟩

def strip228Box0 : CountCover :=
  ⟨⟨⟨(19/70), (229/840)⟩, ⟨(-34473/20000), (-80313/100000)⟩, (12187/50000), (86309/100000), (3557/6250), (42251/50000), (12187/50000), (7479/50000), (51392468404058102157538731095998433967008181648397/38916753050391857576539723825173811933800000000000), ⟨(1111741601/2500000000), (4620948523/10000000000)⟩, ⟨(-159297958433379/200000000000000), (-89287303201113/250000000000000)⟩⟩,
   [⟨⟨(19/70), (1089287303201113/4000000000000000)⟩, [strip228Cell0, strip228Cell1, strip228Cell2, strip228Cell3]⟩,
    ⟨⟨(1089287303201113/4000000000000000), (229/840)⟩, [strip228Cell0, strip228Cell1, strip228Cell2, strip228Cell3, strip228Cell4]⟩]⟩

theorem strip228Box0_checked : strip228Box0.check 16 = true := by decide +kernel

def strip228Box1 : CountCover :=
  ⟨⟨⟨(19/70), (229/840)⟩, ⟨(-40157/50000), (17039/50000)⟩, (14989/100000), (91681/100000), (11007/25000), (69051/100000), (14989/100000), (2291/25000), (40551163735614645511347704264102967791740406632046901486560107/30286356006735579318330252659694618263628558519592800000000000), ⟨(1111741601/2500000000), (2278519407/5000000000)⟩, ⟨(-91498503826899/250000000000000), (38823692175873/250000000000000)⟩⟩,
   [⟨⟨(19/70), (1086176307824127/4000000000000000)⟩, [strip228Cell5, strip228Cell6, strip228Cell7]⟩,
    ⟨⟨(1086176307824127/4000000000000000), (229/840)⟩, [strip228Cell5, strip228Cell6, strip228Cell7, strip228Cell8]⟩]⟩

theorem strip228Box1_checked : strip228Box1.check 16 = true := by decide +kernel

def strip228Box2 : CountCover :=
  ⟨⟨⟨(19/70), (229/840)⟩, ⟨(-40157/50000), (17039/50000)⟩, (5141/25000), (17707/20000), (51849/100000), (76569/100000), (5141/25000), (12743/100000), (263097011549065755531406124687371380979857125359173735166157/197676129986002961550472843321477819116629449996800000000000), ⟨(1111741601/2500000000), (574388809/1250000000)⟩, ⟨(-23065731403013/62500000000000), (9787010916551/62500000000000)⟩⟩,
   [⟨⟨(19/70), (271462989083449/1000000000000000)⟩, [strip228Cell9, strip228Cell10, strip228Cell11, strip228Cell13, strip228Cell14, strip228Cell18]⟩,
    ⟨⟨(271462989083449/1000000000000000), (457/1680)⟩, [strip228Cell9, strip228Cell10, strip228Cell11, strip228Cell13, strip228Cell14, strip228Cell18, strip228Cell19]⟩,
    ⟨⟨(457/1680), (61/224)⟩, [strip228Cell9, strip228Cell10, strip228Cell12, strip228Cell15, strip228Cell17, strip228Cell18, strip228Cell19]⟩,
    ⟨⟨(61/224), (229/840)⟩, [strip228Cell9, strip228Cell10, strip228Cell12, strip228Cell16, strip228Cell17, strip228Cell18, strip228Cell19]⟩]⟩

theorem strip228Box2_checked : strip228Box2.check 16 = true := by decide +kernel

def strip228Box3 : CountCover :=
  ⟨⟨⟨(19/70), (229/840)⟩, ⟨(-40157/50000), (17039/50000)⟩, (5037/25000), (88999/100000), (43501/100000), (74077/100000), (5037/25000), (753/6250), (12961/9600), ⟨(1111741601/2500000000), (4592280507/10000000000)⟩, ⟨(-184412208319599/500000000000000), (78247867558773/500000000000000)⟩⟩,
   [⟨⟨(19/70), (2171752132441227/8000000000000000)⟩, [strip228Cell20, strip228Cell21, strip228Cell22, strip228Cell23, strip228Cell25]⟩,
    ⟨⟨(2171752132441227/8000000000000000), (457/1680)⟩, [strip228Cell20, strip228Cell21, strip228Cell22, strip228Cell23, strip228Cell25, strip228Cell26]⟩,
    ⟨⟨(457/1680), (229/840)⟩, [strip228Cell20, strip228Cell21, strip228Cell22, strip228Cell24, strip228Cell25, strip228Cell26]⟩]⟩

theorem strip228Box3_checked : strip228Box3.check 16 = true := by decide +kernel

def strip228Box4 : CountCover :=
  ⟨⟨⟨(19/70), (229/840)⟩, ⟨(34077/100000), (37117/25000)⟩, (12887/50000), (85397/100000), (58107/100000), (85329/100000), (12887/50000), (15939/100000), (10212755280427716829763510909939607126127370860199/7745283732714177382258706385594997276200000000000), ⟨(1111741601/2500000000), (4630406597/10000000000)⟩, ⟨(37884818537277/250000000000000), (171866801660849/250000000000000)⟩⟩,
   [⟨⟨(19/70), (1087115181462723/4000000000000000)⟩, [strip228Cell27, strip228Cell28, strip228Cell29, strip228Cell30]⟩,
    ⟨⟨(1087115181462723/4000000000000000), (229/840)⟩, [strip228Cell28, strip228Cell29, strip228Cell30]⟩]⟩

theorem strip228Box4_checked : strip228Box4.check 16 = true := by decide +kernel

def strip228Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip228Box0, strip228Box0_checked⟩,
   ⟨strip228Box1, strip228Box1_checked⟩,
   ⟨strip228Box2, strip228Box2_checked⟩,
   ⟨strip228Box3, strip228Box3_checked⟩,
   ⟨strip228Box4, strip228Box4_checked⟩]

end Sharp.Step16.CountPlacement
