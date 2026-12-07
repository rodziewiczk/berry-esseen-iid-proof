module

public import Step16.Cover.Strip227

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip227Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(227/840), (19/70)⟩, ⟨(-1/2), (-3/8)⟩, strip227From0.certified 0 (by decide +kernel)⟩

def strip227Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(227/840), (13/48)⟩, ⟨(-3/8), (-5/16)⟩, strip227From0.certified 1 (by decide +kernel)⟩

def strip227Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(13/48), (19/70)⟩, ⟨(-3/8), (-5/16)⟩, strip227From0.certified 2 (by decide +kernel)⟩

def strip227Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(227/840), (303/1120)⟩, ⟨(-5/16), (-9/32)⟩, strip227From0.certified 3 (by decide +kernel)⟩

def strip227Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(303/1120), (13/48)⟩, ⟨(-5/16), (-9/32)⟩, strip227From0.certified 4 (by decide +kernel)⟩

def strip227Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(227/840), (13/48)⟩, ⟨(-9/32), (-1/4)⟩, strip227From0.certified 5 (by decide +kernel)⟩

def strip227Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(13/48), (911/3360)⟩, ⟨(-5/16), (-9/32)⟩, strip227From0.certified 6 (by decide +kernel)⟩

def strip227Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(911/3360), (19/70)⟩, ⟨(-5/16), (-9/32)⟩, strip227From0.certified 7 (by decide +kernel)⟩

def strip227Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(13/48), (19/70)⟩, ⟨(-9/32), (-1/4)⟩, strip227From0.certified 8 (by decide +kernel)⟩

def strip227Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(227/840), (19/70)⟩, ⟨(-1/4), (-3/16)⟩, strip227From0.certified 9 (by decide +kernel)⟩

def strip227Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(227/840), (19/70)⟩, ⟨(-3/16), (-1/8)⟩, strip227From0.certified 10 (by decide +kernel)⟩

def strip227Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(227/840), (19/70)⟩, ⟨(-1/8), 0⟩, strip227From0.certified 11 (by decide +kernel)⟩

def strip227Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(227/840), (19/70)⟩, ⟨(-1/2), 0⟩, strip227From0.certified 12 (by decide +kernel)⟩

def strip227Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(227/840), (19/70)⟩, ⟨0, (1/4)⟩, strip227From0.certified 13 (by decide +kernel)⟩

def strip227Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(227/840), (19/70)⟩, ⟨(1/4), (1/2)⟩, strip227From0.certified 14 (by decide +kernel)⟩

def strip227Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(227/840), (19/70)⟩, ⟨(-1/4), 0⟩, strip227From0.certified 15 (by decide +kernel)⟩

def strip227Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(227/840), (19/70)⟩, ⟨0, (1/8)⟩, strip227From16.certified 0 (by decide +kernel)⟩

def strip227Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(227/840), (13/48)⟩, ⟨(1/8), (3/16)⟩, strip227From16.certified 1 (by decide +kernel)⟩

def strip227Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(13/48), (19/70)⟩, ⟨(1/8), (3/16)⟩, strip227From16.certified 2 (by decide +kernel)⟩

def strip227Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(227/840), (13/48)⟩, ⟨(-13/16), (-3/4)⟩, strip227From16.certified 3 (by decide +kernel)⟩

def strip227Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(13/48), (19/70)⟩, ⟨(-13/16), (-3/4)⟩, strip227From16.certified 4 (by decide +kernel)⟩

def strip227Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(227/840), (19/70)⟩, ⟨(-3/4), (-1/2)⟩, strip227From16.certified 5 (by decide +kernel)⟩

def strip227Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(227/840), (19/70)⟩, ⟨(-1/4), 0⟩, strip227From16.certified 6 (by decide +kernel)⟩

def strip227Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(227/840), (19/70)⟩, ⟨0, (1/8)⟩, strip227From16.certified 7 (by decide +kernel)⟩

def strip227Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(227/840), (19/70)⟩, ⟨0, (1/4)⟩, strip227From16.certified 8 (by decide +kernel)⟩

def strip227Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(227/840), (4324931127851453/16000000000000000)⟩, ⟨(3/16), (7/32)⟩, strip227From16.certified 9 (by decide +kernel)⟩

def strip227Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(227/840), (13/48)⟩, ⟨(-25/32), (-3/4)⟩, strip227From16.certified 10 (by decide +kernel)⟩

def strip227Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(13/48), (19/70)⟩, ⟨(-25/32), (-3/4)⟩, strip227From16.certified 11 (by decide +kernel)⟩

def strip227Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(227/840), (19/70)⟩, ⟨(-3/4), (-1/2)⟩, strip227From16.certified 12 (by decide +kernel)⟩

def strip227Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(227/840), (19/70)⟩, ⟨(-5/8), (-1/2)⟩, strip227From16.certified 13 (by decide +kernel)⟩

def strip227Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(227/840), (19/70)⟩, ⟨(-1/2), (-1/4)⟩, strip227From16.certified 14 (by decide +kernel)⟩

def strip227Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(227/840), (19/70)⟩, ⟨(-1/4), 0⟩, strip227From16.certified 15 (by decide +kernel)⟩

def strip227Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(227/840), (19/70)⟩, ⟨0, (1/2)⟩, strip227From32.certified 0 (by decide +kernel)⟩

def strip227Box0 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(-34473/20000), (-80313/100000)⟩, (503/2000), (10733/12500), (14467/25000), (21373/25000), (503/2000), (7663/50000), (127793594447215018827051490430416127673114315973/96669991475065814873197411320415649811250000000), ⟨(888165451/2000000000), (4620323063/10000000000)⟩, ⟨(-159276396950799/200000000000000), (-71331231866163/200000000000000)⟩⟩,
   [⟨⟨(227/840), (303/1120)⟩, [strip227Cell0, strip227Cell1, strip227Cell3, strip227Cell5, strip227Cell9, strip227Cell10, strip227Cell11]⟩,
    ⟨⟨(303/1120), (13/48)⟩, [strip227Cell0, strip227Cell1, strip227Cell4, strip227Cell5, strip227Cell9, strip227Cell10, strip227Cell11]⟩,
    ⟨⟨(13/48), (911/3360)⟩, [strip227Cell0, strip227Cell2, strip227Cell6, strip227Cell8, strip227Cell9, strip227Cell10, strip227Cell11]⟩,
    ⟨⟨(911/3360), (19/70)⟩, [strip227Cell0, strip227Cell2, strip227Cell7, strip227Cell8, strip227Cell9, strip227Cell10, strip227Cell11]⟩]⟩

theorem strip227Box0_checked : strip227Box0.check 16 = true := by decide +kernel

def strip227Box1 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(-40157/50000), (17039/50000)⟩, (1477/10000), (11477/12500), (21849/50000), (68699/100000), (1477/10000), (561/6250), (1811781559652525815595420735052557603387034570397548292889/1349080789985599922740132681771740957457405208901523437500), ⟨(888165451/2000000000), (2274787639/5000000000)⟩, ⟨(-91348647219323/250000000000000), (38760106580921/250000000000000)⟩⟩,
   [⟨⟨(227/840), (19/70)⟩, [strip227Cell12, strip227Cell13, strip227Cell14]⟩]⟩

theorem strip227Box1_checked : strip227Box1.check 16 = true := by decide +kernel

def strip227Box2 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(-40157/50000), (17039/50000)⟩, (10249/50000), (88599/100000), (25973/50000), (38307/50000), (10249/50000), (12631/100000), (256735112920482674515769405670779389998356669148411571260137/192371320197857036533101550156734282377854775275868437500000), ⟨(888165451/2000000000), (2294375471/5000000000)⟩, ⟨(-92135235788947/250000000000000), (39093863650369/250000000000000)⟩⟩,
   [⟨⟨(227/840), (13/48)⟩, [strip227Cell15, strip227Cell16, strip227Cell17, strip227Cell19, strip227Cell21]⟩,
    ⟨⟨(13/48), (19/70)⟩, [strip227Cell15, strip227Cell16, strip227Cell18, strip227Cell20, strip227Cell21]⟩]⟩

theorem strip227Box2_checked : strip227Box2.check 16 = true := by decide +kernel

def strip227Box3 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(-40157/50000), (-10343/20000)⟩, (10913/50000), (88279/100000), (1871/4000), (39337/50000), (10913/50000), (13041/100000), (12961/9600), ⟨(888165451/2000000000), (4597785903/10000000000)⟩, ⟨(-184633288506771/500000000000000), (-9186295259693/40000000000000)⟩⟩,
   [⟨⟨(227/840), (19/70)⟩, [strip227Cell22, strip227Cell23]⟩]⟩

theorem strip227Box3_checked : strip227Box3.check 16 = true := by decide +kernel

def strip227Box4 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(-12929/25000), (-11559/50000)⟩, (4353/25000), (90293/100000), (1929/5000), (34821/50000), (4353/25000), (10517/100000), (12961/9600), ⟨(888165451/2000000000), (4567686527/10000000000)⟩, ⟨(-59055619107583/250000000000000), (-10266304448109/100000000000000)⟩⟩,
   [⟨⟨(227/840), (19/70)⟩, [strip227Cell24]⟩]⟩

theorem strip227Box4_checked : strip227Box4.check 16 = true := by decide +kernel

def strip227Box5 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(-23119/100000), (17039/50000)⟩, (10547/50000), (11079/12500), (5707/12500), (76717/100000), (10547/50000), (6289/50000), (12961/9600), ⟨(888165451/2000000000), (4592807987/10000000000)⟩, ⟨(-106181127851453/1000000000000000), (78256855290493/500000000000000)⟩⟩,
   [⟨⟨(227/840), (4324931127851453/16000000000000000)⟩, [strip227Cell25, strip227Cell26, strip227Cell28]⟩,
    ⟨⟨(4324931127851453/16000000000000000), (13/48)⟩, [strip227Cell26, strip227Cell28]⟩,
    ⟨⟨(13/48), (19/70)⟩, [strip227Cell27, strip227Cell28]⟩]⟩

theorem strip227Box5_checked : strip227Box5.check 16 = true := by decide +kernel

def strip227Box6 : CountCover :=
  ⟨⟨⟨(227/840), (19/70)⟩, ⟨(34077/100000), (37117/25000)⟩, (13789/50000), (84257/100000), (29963/50000), (87171/100000), (13789/50000), (17029/100000), (126329977802953851445906261532175676002007370877/95826344646650825287306890025450387851250000000), ⟨(888165451/2000000000), (2318357997/5000000000)⟩, ⟨(30266014073727/200000000000000), (86050493774649/125000000000000)⟩⟩,
   [⟨⟨(227/840), (19/70)⟩, [strip227Cell29, strip227Cell30, strip227Cell31, strip227Cell32]⟩]⟩

theorem strip227Box6_checked : strip227Box6.check 16 = true := by decide +kernel

def strip227Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip227Box0, strip227Box0_checked⟩,
   ⟨strip227Box1, strip227Box1_checked⟩,
   ⟨strip227Box2, strip227Box2_checked⟩,
   ⟨strip227Box3, strip227Box3_checked⟩,
   ⟨strip227Box4, strip227Box4_checked⟩,
   ⟨strip227Box5, strip227Box5_checked⟩,
   ⟨strip227Box6, strip227Box6_checked⟩]

end Sharp.Step16.CountPlacement
