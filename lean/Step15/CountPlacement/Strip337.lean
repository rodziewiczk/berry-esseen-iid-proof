module

public import Step15.Cover.Strip337

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip337Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(337/840), (169/420)⟩, ⟨0, (1/2)⟩, strip337From0.certified 0 (by decide +kernel)⟩

def strip337Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(337/840), (169/420)⟩, ⟨(-1/2), 0⟩, strip337From0.certified 1 (by decide +kernel)⟩

def strip337Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(337/840), (169/420)⟩, ⟨(-1/2), 0⟩, strip337From0.certified 2 (by decide +kernel)⟩

def strip337Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(337/840), (169/420)⟩, ⟨0, (1/2)⟩, strip337From0.certified 3 (by decide +kernel)⟩

def strip337Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(337/840), (169/420)⟩, ⟨0, (1/2)⟩, strip337From0.certified 4 (by decide +kernel)⟩

def strip337Box0 : CountCover :=
  ⟨⟨⟨(337/840), (169/420)⟩, ⟨(-112571/100000), (-15209/20000)⟩, (4283/100000), (96713/100000), (31521/100000), (22359/50000), (4283/100000), (2129/50000), (635092548733/600000000000), ⟨(196055779/400000000), (246640353/500000000)⟩, ⟨(-27764551177563/50000000000000), (-2981812342811/8000000000000)⟩⟩,
   [⟨⟨(337/840), (169/420)⟩, [strip337Cell0, strip337Cell1]⟩]⟩

theorem strip337Box0_checked : strip337Box0.check 15 = true := by decide +kernel

def strip337Box1 : CountCover :=
  ⟨⟨⟨(337/840), (169/420)⟩, ⟨(-38023/50000), (40899/100000)⟩, (52/625), (93741/100000), (34801/100000), (48841/100000), (52/625), (8251/100000), (635092548733/600000000000), ⟨(196055779/400000000), (2480005989/5000000000)⟩, ⟨(-94297267719747/250000000000000), (101429764944111/500000000000000)⟩⟩,
   [⟨⟨(337/840), (169/420)⟩, [strip337Cell2, strip337Cell3]⟩]⟩

theorem strip337Box1_checked : strip337Box1.check 15 = true := by decide +kernel

def strip337Box2 : CountCover :=
  ⟨⟨⟨(337/840), (169/420)⟩, ⟨(20449/50000), (43531/50000)⟩, (4819/100000), (19259/20000), (15839/50000), (9011/20000), (4819/100000), (959/20000), (635092548733/600000000000), ⟨(196055779/400000000), (4936427739/10000000000)⟩, ⟨(4009144624771/20000000000000), (214887635906409/500000000000000)⟩⟩,
   [⟨⟨(337/840), (169/420)⟩, [strip337Cell4]⟩]⟩

theorem strip337Box2_checked : strip337Box2.check 15 = true := by decide +kernel

def strip337Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip337Box0, strip337Box0_checked⟩,
   ⟨strip337Box1, strip337Box1_checked⟩,
   ⟨strip337Box2, strip337Box2_checked⟩]

end Sharp.Step15.CountPlacement
