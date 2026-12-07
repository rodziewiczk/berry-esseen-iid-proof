module

public import Step15.Cover.Strip325

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip325Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(65/168), (163/420)⟩, ⟨0, (1/2)⟩, strip325From0.certified 0 (by decide +kernel)⟩

def strip325Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(65/168), (163/420)⟩, ⟨0, (1/2)⟩, strip325From0.certified 1 (by decide +kernel)⟩

def strip325Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(65/168), (163/420)⟩, ⟨(-1/2), 0⟩, strip325From0.certified 2 (by decide +kernel)⟩

def strip325Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(65/168), (163/420)⟩, ⟨0, (1/2)⟩, strip325From0.certified 3 (by decide +kernel)⟩

def strip325Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(65/168), (163/420)⟩, ⟨(-3/4), (-1/2)⟩, strip325From0.certified 4 (by decide +kernel)⟩

def strip325Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(65/168), (163/420)⟩, ⟨(-1/2), 0⟩, strip325From0.certified 5 (by decide +kernel)⟩

def strip325Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(65/168), (31/80)⟩, ⟨0, (1/16)⟩, strip325From0.certified 6 (by decide +kernel)⟩

def strip325Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(31/80), (163/420)⟩, ⟨0, (1/16)⟩, strip325From0.certified 7 (by decide +kernel)⟩

def strip325Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(65/168), (163/420)⟩, ⟨0, (1/2)⟩, strip325From0.certified 8 (by decide +kernel)⟩

def strip325Box0 : CountCover :=
  ⟨⟨⟨(65/168), (163/420)⟩, ⟨(-131349/100000), (-15209/20000)⟩, (3597/50000), (5923/6250), (34697/100000), (12493/25000), (3597/50000), (3403/50000), (2262585705487/2100000000000), ⟨(974083091/2000000000), (246106341/500000000)⟩, ⟨(-32325821784009/50000000000000), (-14814829731019/40000000000000)⟩⟩,
   [⟨⟨(65/168), (163/420)⟩, [strip325Cell0]⟩]⟩

theorem strip325Box0_checked : strip325Box0.check 15 = true := by decide +kernel

def strip325Box1 : CountCover :=
  ⟨⟨⟨(65/168), (163/420)⟩, ⟨(-38023/50000), (40899/100000)⟩, (637/6250), (23129/25000), (36281/100000), (26169/50000), (637/6250), (9649/100000), (2262585705487/2100000000000), ⟨(974083091/2000000000), (988477599/2000000000)⟩, ⟨(-37584883746777/100000000000000), (40427745321501/200000000000000)⟩⟩,
   [⟨⟨(65/168), (163/420)⟩, [strip325Cell1, strip325Cell2, strip325Cell3]⟩]⟩

theorem strip325Box1_checked : strip325Box1.check 15 = true := by decide +kernel

def strip325Box2 : CountCover :=
  ⟨⟨⟨(65/168), (163/420)⟩, ⟨(-38023/50000), (40899/100000)⟩, (3123/12500), (81713/100000), (59509/100000), (41199/50000), (12489/50000), (3123/12500), (15361/12000), ⟨(974083091/2000000000), (5041163797/10000000000)⟩, ⟨(-191680171053331/500000000000000), (206178558133503/1000000000000000)⟩⟩,
   [⟨⟨(65/168), (31/80)⟩, [strip325Cell4, strip325Cell5, strip325Cell6]⟩,
    ⟨⟨(31/80), (163/420)⟩, [strip325Cell4, strip325Cell5, strip325Cell7]⟩]⟩

theorem strip325Box2_checked : strip325Box2.check 15 = true := by decide +kernel

def strip325Box3 : CountCover :=
  ⟨⟨⟨(65/168), (163/420)⟩, ⟨(20449/50000), (93141/100000)⟩, (184/3125), (239/250), (16281/50000), (47999/100000), (184/3125), (5621/100000), (2262585705487/2100000000000), ⟨(974083091/2000000000), (1228318611/2500000000)⟩, ⟨(19919025127859/100000000000000), (114406823747151/250000000000000)⟩⟩,
   [⟨⟨(65/168), (163/420)⟩, [strip325Cell8]⟩]⟩

theorem strip325Box3_checked : strip325Box3.check 15 = true := by decide +kernel

def strip325Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip325Box0, strip325Box0_checked⟩,
   ⟨strip325Box1, strip325Box1_checked⟩,
   ⟨strip325Box2, strip325Box2_checked⟩,
   ⟨strip325Box3, strip325Box3_checked⟩]

end Sharp.Step15.CountPlacement
