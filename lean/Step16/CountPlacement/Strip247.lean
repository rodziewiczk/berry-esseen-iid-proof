module

public import Step16.Cover.Strip247

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip247Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(247/840), (31/105)⟩, ⟨(-1/2), 0⟩, strip247From0.certified 0 (by decide +kernel)⟩

def strip247Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(247/840), (31/105)⟩, ⟨0, (1/8)⟩, strip247From0.certified 1 (by decide +kernel)⟩

def strip247Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(247/840), (31/105)⟩, ⟨(1/8), (3/16)⟩, strip247From0.certified 2 (by decide +kernel)⟩

def strip247Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(247/840), (31/105)⟩, ⟨(-13/16), (-3/4)⟩, strip247From0.certified 3 (by decide +kernel)⟩

def strip247Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(247/840), (31/105)⟩, ⟨(-3/4), (-1/2)⟩, strip247From0.certified 4 (by decide +kernel)⟩

def strip247Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(247/840), (31/105)⟩, ⟨(-1/2), 0⟩, strip247From0.certified 5 (by decide +kernel)⟩

def strip247Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(247/840), (31/105)⟩, ⟨0, (1/8)⟩, strip247From0.certified 6 (by decide +kernel)⟩

def strip247Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(247/840), (33/112)⟩, ⟨(1/8), (3/16)⟩, strip247From0.certified 7 (by decide +kernel)⟩

def strip247Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(33/112), (31/105)⟩, ⟨(1/8), (3/16)⟩, strip247From0.certified 8 (by decide +kernel)⟩

def strip247Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(247/840), (33/112)⟩, ⟨(-13/16), (-3/4)⟩, strip247From0.certified 9 (by decide +kernel)⟩

def strip247Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(33/112), (31/105)⟩, ⟨(-13/16), (-3/4)⟩, strip247From0.certified 10 (by decide +kernel)⟩

def strip247Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(247/840), (31/105)⟩, ⟨(-3/4), (-1/2)⟩, strip247From0.certified 11 (by decide +kernel)⟩

def strip247Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(247/840), (31/105)⟩, ⟨(-11/16), (-5/8)⟩, strip247From0.certified 12 (by decide +kernel)⟩

def strip247Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(247/840), (31/105)⟩, ⟨(-5/8), (-1/2)⟩, strip247From0.certified 13 (by decide +kernel)⟩

def strip247Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(247/840), (31/105)⟩, ⟨(-1/2), (-3/8)⟩, strip247From0.certified 14 (by decide +kernel)⟩

def strip247Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(247/840), (31/105)⟩, ⟨(-3/8), (-5/16)⟩, strip247From0.certified 15 (by decide +kernel)⟩

def strip247Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(247/840), (31/105)⟩, ⟨(-5/16), (-1/4)⟩, strip247From16.certified 0 (by decide +kernel)⟩

def strip247Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(247/840), (31/105)⟩, ⟨(-1/4), 0⟩, strip247From16.certified 1 (by decide +kernel)⟩

def strip247Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(247/840), (31/105)⟩, ⟨(-1/2), 0⟩, strip247From16.certified 2 (by decide +kernel)⟩

def strip247Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(247/840), (31/105)⟩, ⟨0, (1/4)⟩, strip247From16.certified 3 (by decide +kernel)⟩

def strip247Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(247/840), (31/105)⟩, ⟨(1/4), (1/2)⟩, strip247From16.certified 4 (by decide +kernel)⟩

def strip247Box0 : CountCover :=
  ⟨⟨⟨(247/840), (31/105)⟩, ⟨(-6631/4000), (-77291/100000)⟩, (8011/50000), (2837/3125), (45579/100000), (14303/20000), (8011/50000), (547/5000), (3312741111797273965533233519999698545424763875432844115934877/2602333019409050519264546330596578529881449793799560000000000), ⟨(455613451/1000000000), (186798849/400000000)⟩, ⟨(-1238663167719/1600000000000), (-35214819241241/100000000000000)⟩⟩,
   [⟨⟨(247/840), (31/105)⟩, [strip247Cell0, strip247Cell1, strip247Cell2, strip247Cell3, strip247Cell4]⟩]⟩

theorem strip247Box0_checked : strip247Box0.check 16 = true := by decide +kernel

def strip247Box1 : CountCover :=
  ⟨⟨⟨(247/840), (31/105)⟩, ⟨(-167013/100000), (-77291/100000)⟩, (37/200), (89439/100000), (47629/100000), (3677/5000), (37/200), (6053/50000), (42058267653649493168464837364662266930555176190324212128164197/33215075517066718241024445693664214856874647328420785000000000), ⟨(455613451/1000000000), (4686523897/10000000000)⟩, ⟨(-782710415609661/1000000000000000), (-35214819241241/100000000000000)⟩⟩,
   [⟨⟨(247/840), (33/112)⟩, [strip247Cell5, strip247Cell6, strip247Cell7, strip247Cell9, strip247Cell11]⟩,
    ⟨⟨(33/112), (31/105)⟩, [strip247Cell5, strip247Cell6, strip247Cell8, strip247Cell10, strip247Cell11]⟩]⟩

theorem strip247Box1_checked : strip247Box1.check 16 = true := by decide +kernel

def strip247Box2 : CountCover :=
  ⟨⟨⟨(247/840), (31/105)⟩, ⟨(-19323/25000), (36093/100000)⟩, (11957/50000), (86017/100000), (26193/50000), (38701/50000), (11957/50000), (2007/12500), (1012050815485033858246299556469359155403543918851667066083847/802036959119963164710266060557132101202652263492878750000000), ⟨(455613451/1000000000), (1180621691/2500000000)⟩, ⟨(-22813152935193/62500000000000), (42612178693263/250000000000000)⟩⟩,
   [⟨⟨(247/840), (31/105)⟩, [strip247Cell12, strip247Cell13, strip247Cell14, strip247Cell15, strip247Cell16, strip247Cell17]⟩]⟩

theorem strip247Box2_checked : strip247Box2.check 16 = true := by decide +kernel

def strip247Box3 : CountCover :=
  ⟨⟨⟨(247/840), (31/105)⟩, ⟨(9023/25000), (37369/25000)⟩, (18591/100000), (11173/12500), (23809/50000), (73293/100000), (18591/100000), (2433/20000), (3507293460145454827875859466168869879503068403503336019996231/2770144256356419614435976152954838712833979591074523750000000), ⟨(455613451/1000000000), (4687130651/10000000000)⟩, ⟨(4111000168373/25000000000000), (175153385297219/250000000000000)⟩⟩,
   [⟨⟨(247/840), (31/105)⟩, [strip247Cell18, strip247Cell19, strip247Cell20]⟩]⟩

theorem strip247Box3_checked : strip247Box3.check 16 = true := by decide +kernel

def strip247Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip247Box0, strip247Box0_checked⟩,
   ⟨strip247Box1, strip247Box1_checked⟩,
   ⟨strip247Box2, strip247Box2_checked⟩,
   ⟨strip247Box3, strip247Box3_checked⟩]

end Sharp.Step16.CountPlacement
