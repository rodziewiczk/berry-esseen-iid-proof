module

public import Step16.Cover.Strip295

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip295Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(59/168), (37/105)⟩, ⟨(-1/2), 0⟩, strip295From0.certified 0 (by decide +kernel)⟩

def strip295Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(59/168), (37/105)⟩, ⟨0, (1/2)⟩, strip295From0.certified 1 (by decide +kernel)⟩

def strip295Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(59/168), (22487537071377/64000000000000)⟩, ⟨(-13/16), (-3/4)⟩, strip295From0.certified 2 (by decide +kernel)⟩

def strip295Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(59/168), (37/105)⟩, ⟨(-3/4), (-1/2)⟩, strip295From0.certified 3 (by decide +kernel)⟩

def strip295Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(59/168), (37/105)⟩, ⟨(-1/2), (-1/4)⟩, strip295From0.certified 4 (by decide +kernel)⟩

def strip295Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(59/168), (37/105)⟩, ⟨(-1/4), 0⟩, strip295From0.certified 5 (by decide +kernel)⟩

def strip295Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(59/168), (37/105)⟩, ⟨(-1/2), 0⟩, strip295From0.certified 6 (by decide +kernel)⟩

def strip295Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(59/168), (37/105)⟩, ⟨0, (1/2)⟩, strip295From0.certified 7 (by decide +kernel)⟩

def strip295Box0 : CountCover :=
  ⟨⟨⟨(59/168), (37/105)⟩, ⟨(-147791/100000), (-9503/12500)⟩, (1383/12500), (9287/10000), (37223/100000), (11441/20000), (1383/12500), (1157/12500), (398260930947/350000000000), ⟨(298338973/625000000), (48489547/100000000)⟩, ⟨(-7166318640677/10000000000000), (-2835115260419/7812500000000)⟩⟩,
   [⟨⟨(59/168), (37/105)⟩, [strip295Cell0, strip295Cell1]⟩]⟩

theorem strip295Box0_checked : strip295Box0.check 16 = true := by decide +kernel

def strip295Box1 : CountCover :=
  ⟨⟨⟨(59/168), (37/105)⟩, ⟨(-3041/4000), (36937/100000)⟩, (17711/100000), (17741/20000), (43251/100000), (2002/3125), (17711/100000), (14641/100000), (398260930947/350000000000), ⟨(298338973/625000000), (489160497/1000000000)⟩, ⟨(-1487537071377/4000000000000), (18068121277689/100000000000000)⟩⟩,
   [⟨⟨(59/168), (22487537071377/64000000000000)⟩, [strip295Cell2, strip295Cell3, strip295Cell4, strip295Cell5]⟩,
    ⟨⟨(22487537071377/64000000000000), (37/105)⟩, [strip295Cell3, strip295Cell4, strip295Cell5]⟩]⟩

theorem strip295Box1_checked : strip295Box1.check 16 = true := by decide +kernel

def strip295Box2 : CountCover :=
  ⟨⟨⟨(59/168), (37/105)⟩, ⟨(4617/12500), (106387/100000)⟩, (2131/25000), (23607/25000), (34497/100000), (27303/50000), (2131/25000), (7219/100000), (398260930947/350000000000), ⟨(298338973/625000000), (1208139367/2500000000)⟩, ⟨(1377431038341/7812500000000), (128530322837029/250000000000000)⟩⟩,
   [⟨⟨(59/168), (37/105)⟩, [strip295Cell6, strip295Cell7]⟩]⟩

theorem strip295Box2_checked : strip295Box2.check 16 = true := by decide +kernel

def strip295Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip295Box0, strip295Box0_checked⟩,
   ⟨strip295Box1, strip295Box1_checked⟩,
   ⟨strip295Box2, strip295Box2_checked⟩]

end Sharp.Step16.CountPlacement
