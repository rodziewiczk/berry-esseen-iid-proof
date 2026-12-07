module

public import Step15.Cover.Strip295

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip295Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(59/168), (37/105)⟩, ⟨(-1/2), 0⟩, strip295From0.certified 0 (by decide +kernel)⟩

def strip295Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(59/168), (37/105)⟩, ⟨(-1/2), 0⟩, strip295From0.certified 1 (by decide +kernel)⟩

def strip295Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(59/168), (37/105)⟩, ⟨0, (1/8)⟩, strip295From0.certified 2 (by decide +kernel)⟩

def strip295Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(59/168), (197/560)⟩, ⟨(1/8), (3/16)⟩, strip295From0.certified 3 (by decide +kernel)⟩

def strip295Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(197/560), (37/105)⟩, ⟨(1/8), (3/16)⟩, strip295From0.certified 4 (by decide +kernel)⟩

def strip295Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(59/168), (37/105)⟩, ⟨(3/16), (1/4)⟩, strip295From0.certified 5 (by decide +kernel)⟩

def strip295Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(59/168), (37/105)⟩, ⟨(1/4), (1/2)⟩, strip295From0.certified 6 (by decide +kernel)⟩

def strip295Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(59/168), (37/105)⟩, ⟨(-1/2), 0⟩, strip295From0.certified 7 (by decide +kernel)⟩

def strip295Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(59/168), (37/105)⟩, ⟨0, (1/16)⟩, strip295From0.certified 8 (by decide +kernel)⟩

def strip295Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(59/168), (197/560)⟩, ⟨(1/16), (1/8)⟩, strip295From0.certified 9 (by decide +kernel)⟩

def strip295Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(197/560), (37/105)⟩, ⟨(1/16), (1/8)⟩, strip295From0.certified 10 (by decide +kernel)⟩

def strip295Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(59/168), (197/560)⟩, ⟨(1/8), (5/32)⟩, strip295From0.certified 11 (by decide +kernel)⟩

def strip295Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(59/168), (197/560)⟩, ⟨(-27/32), (-13/16)⟩, strip295From0.certified 12 (by decide +kernel)⟩

def strip295Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(197/560), (169/480)⟩, ⟨(1/8), (5/32)⟩, strip295From0.certified 13 (by decide +kernel)⟩

def strip295Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(169/480), (37/105)⟩, ⟨(1/8), (5/32)⟩, strip295From0.certified 14 (by decide +kernel)⟩

def strip295Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(197/560), (37/105)⟩, ⟨(-27/32), (-13/16)⟩, strip295From0.certified 15 (by decide +kernel)⟩

def strip295Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(59/168), (37/105)⟩, ⟨(-13/16), (-3/4)⟩, strip295From16.certified 0 (by decide +kernel)⟩

def strip295Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(59/168), (37/105)⟩, ⟨(-3/4), (-1/2)⟩, strip295From16.certified 1 (by decide +kernel)⟩

def strip295Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(59/168), (37/105)⟩, ⟨0, (1/2)⟩, strip295From16.certified 2 (by decide +kernel)⟩

def strip295Cell19 : CountRectangle :=
  ⟨19, 6, ⟨(59/168), (37/105)⟩, ⟨(-1/2), 0⟩, strip295From16.certified 3 (by decide +kernel)⟩

def strip295Box0 : CountCover :=
  ⟨⟨⟨(59/168), (37/105)⟩, ⟨(-75673/50000), (-7727/10000)⟩, (12971/100000), (91159/100000), (20043/50000), (60453/100000), (12971/100000), (5393/50000), (398260930947/350000000000), ⟨(298338973/625000000), (38934279/80000000)⟩, ⟨(-2946273694767/4000000000000), (-2305265244371/6250000000000)⟩⟩,
   [⟨⟨(59/168), (37/105)⟩, [strip295Cell0]⟩]⟩

theorem strip295Box0_checked : strip295Box0.check 15 = true := by decide +kernel

def strip295Box1 : CountCover :=
  ⟨⟨⟨(59/168), (37/105)⟩, ⟨(-77271/100000), (20041/50000)⟩, (14261/100000), (90221/100000), (20421/50000), (61723/100000), (14261/100000), (6111/50000), (398260930947/350000000000), ⟨(298338973/625000000), (4875612271/10000000000)⟩, ⟨(-376743435792441/1000000000000000), (97712145523111/500000000000000)⟩⟩,
   [⟨⟨(59/168), (197/560)⟩, [strip295Cell1, strip295Cell2, strip295Cell3, strip295Cell5, strip295Cell6]⟩,
    ⟨⟨(197/560), (37/105)⟩, [strip295Cell1, strip295Cell2, strip295Cell4, strip295Cell5, strip295Cell6]⟩]⟩

theorem strip295Box1_checked : strip295Box1.check 15 = true := by decide +kernel

def strip295Box2 : CountCover :=
  ⟨⟨⟨(59/168), (37/105)⟩, ⟨(-77271/100000), (20041/50000)⟩, (3859/25000), (11187/12500), (5209/12500), (31259/50000), (3859/25000), (12739/100000), (398260930947/350000000000), ⟨(298338973/625000000), (4883638843/10000000000)⟩, ⟨(-377363657037453/1000000000000000), (97873006052563/500000000000000)⟩⟩,
   [⟨⟨(59/168), (197/560)⟩, [strip295Cell7, strip295Cell8, strip295Cell9, strip295Cell11, strip295Cell12, strip295Cell16, strip295Cell17]⟩,
    ⟨⟨(197/560), (169/480)⟩, [strip295Cell7, strip295Cell8, strip295Cell10, strip295Cell13, strip295Cell15, strip295Cell16, strip295Cell17]⟩,
    ⟨⟨(169/480), (37/105)⟩, [strip295Cell7, strip295Cell8, strip295Cell10, strip295Cell14, strip295Cell15, strip295Cell16, strip295Cell17]⟩]⟩

theorem strip295Box2_checked : strip295Box2.check 15 = true := by decide +kernel

def strip295Box3 : CountCover :=
  ⟨⟨⟨(59/168), (37/105)⟩, ⟨(40081/100000), (22153/20000)⟩, (9313/100000), (2924/3125), (18063/50000), (56349/100000), (9313/100000), (1961/25000), (398260930947/350000000000), ⟨(298338973/625000000), (968333173/2000000000)⟩, ⟨(11957724376813/62500000000000), (21451484781469/40000000000000)⟩⟩,
   [⟨⟨(59/168), (37/105)⟩, [strip295Cell18, strip295Cell19]⟩]⟩

theorem strip295Box3_checked : strip295Box3.check 15 = true := by decide +kernel

def strip295Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip295Box0, strip295Box0_checked⟩,
   ⟨strip295Box1, strip295Box1_checked⟩,
   ⟨strip295Box2, strip295Box2_checked⟩,
   ⟨strip295Box3, strip295Box3_checked⟩]

end Sharp.Step15.CountPlacement
