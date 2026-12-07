module

public import Eighteen.Cover.Strip247

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip247Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(247/840), (31/105)⟩, ⟨(-3/4), (-1/2)⟩, strip247From0.certified 0 (by decide +kernel)⟩

def strip247Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(247/840), (31/105)⟩, ⟨(-1/2), (-3/8)⟩, strip247From0.certified 1 (by decide +kernel)⟩

def strip247Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(247/840), (31/105)⟩, ⟨(-3/8), (-1/4)⟩, strip247From0.certified 2 (by decide +kernel)⟩

def strip247Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(247/840), (31/105)⟩, ⟨(-1/4), 0⟩, strip247From0.certified 3 (by decide +kernel)⟩

def strip247Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(247/840), (31/105)⟩, ⟨(-1/2), 0⟩, strip247From0.certified 4 (by decide +kernel)⟩

def strip247Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(247/840), (31/105)⟩, ⟨0, (1/8)⟩, strip247From0.certified 5 (by decide +kernel)⟩

def strip247Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(247/840), (33/112)⟩, ⟨(1/8), (3/16)⟩, strip247From0.certified 6 (by decide +kernel)⟩

def strip247Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(33/112), (31/105)⟩, ⟨(1/8), (3/16)⟩, strip247From0.certified 7 (by decide +kernel)⟩

def strip247Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(247/840), (31/105)⟩, ⟨(-13/16), (-3/4)⟩, strip247From0.certified 8 (by decide +kernel)⟩

def strip247Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(247/840), (31/105)⟩, ⟨(1/4), (1/2)⟩, strip247From0.certified 9 (by decide +kernel)⟩

def strip247Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(247/840), (31/105)⟩, ⟨0, (1/2)⟩, strip247From0.certified 10 (by decide +kernel)⟩

def strip247Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(247/840), (31/105)⟩, ⟨(-1/2), 0⟩, strip247From0.certified 11 (by decide +kernel)⟩

def strip247Box0 : CountCover :=
  ⟨⟨⟨(247/840), (31/105)⟩, ⟨(-183953/100000), (-37869/50000)⟩, (1101/5000), (88797/100000), (24131/50000), (36753/50000), (1101/5000), (14347/100000), (21708078684552964117713035773550839987957189650847773882956669/17165404230357417197355861497658631761085553720216445000000000), ⟨(455613451/1000000000), (4693675487/10000000000)⟩, ⟨(-863415686860111/1000000000000000), (-17253625775919/50000000000000)⟩⟩,
   [⟨⟨(247/840), (31/105)⟩, [strip247Cell0, strip247Cell1, strip247Cell2, strip247Cell3]⟩]⟩

theorem strip247Box0_checked : strip247Box0.check 18 = true := by decide +kernel

def strip247Box1 : CountCover :=
  ⟨⟨⟨(247/840), (31/105)⟩, ⟨(-75739/100000), (8119/25000)⟩, (8159/50000), (91669/100000), (10579/25000), (16743/25000), (8159/50000), (2691/25000), (271865662871701595139455197240337098972943249673471006877709/213792601392313020503036436370449883443252913049045000000000), ⟨(455613451/1000000000), (4659808129/10000000000)⟩, ⟨(-352929207882331/1000000000000000), (37832982199351/250000000000000)⟩⟩,
   [⟨⟨(247/840), (33/112)⟩, [strip247Cell4, strip247Cell5, strip247Cell6, strip247Cell8, strip247Cell9]⟩,
    ⟨⟨(33/112), (31/105)⟩, [strip247Cell4, strip247Cell5, strip247Cell7, strip247Cell8, strip247Cell9]⟩]⟩

theorem strip247Box1_checked : strip247Box1.check 18 = true := by decide +kernel

def strip247Box2 : CountCover :=
  ⟨⟨⟨(247/840), (31/105)⟩, ⟨(1299/4000), (62279/50000)⟩, (1093/10000), (18879/20000), (38209/100000), (31811/50000), (1093/10000), (3667/50000), (7045526387750006138280718531136551407295846959539/5522231649013990829539214762725684478670000000000), ⟨(455613451/1000000000), (2313789017/5000000000)⟩, ⟨(591841872849/4000000000000), (144100466189743/250000000000000)⟩⟩,
   [⟨⟨(247/840), (31/105)⟩, [strip247Cell10, strip247Cell11]⟩]⟩

theorem strip247Box2_checked : strip247Box2.check 18 = true := by decide +kernel

def strip247Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip247Box0, strip247Box0_checked⟩,
   ⟨strip247Box1, strip247Box1_checked⟩,
   ⟨strip247Box2, strip247Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
