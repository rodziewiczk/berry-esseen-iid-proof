module

public import Step15.Cover.Strip305

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip305Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(61/168), (51/140)⟩, ⟨(-1/2), 0⟩, strip305From0.certified 0 (by decide +kernel)⟩

def strip305Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(61/168), (51/140)⟩, ⟨0, (1/2)⟩, strip305From0.certified 1 (by decide +kernel)⟩

def strip305Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(61/168), (51/140)⟩, ⟨0, (1/8)⟩, strip305From0.certified 2 (by decide +kernel)⟩

def strip305Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(61/168), (611/1680)⟩, ⟨(1/8), (3/16)⟩, strip305From0.certified 3 (by decide +kernel)⟩

def strip305Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(611/1680), (51/140)⟩, ⟨(1/8), (3/16)⟩, strip305From0.certified 4 (by decide +kernel)⟩

def strip305Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(61/168), (51/140)⟩, ⟨(3/16), (1/4)⟩, strip305From0.certified 5 (by decide +kernel)⟩

def strip305Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(61/168), (51/140)⟩, ⟨(-3/4), (-1/2)⟩, strip305From0.certified 6 (by decide +kernel)⟩

def strip305Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(61/168), (51/140)⟩, ⟨(-1/2), 0⟩, strip305From0.certified 7 (by decide +kernel)⟩

def strip305Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(61/168), (51/140)⟩, ⟨(-1/2), 0⟩, strip305From0.certified 8 (by decide +kernel)⟩

def strip305Box0 : CountCover :=
  ⟨⟨⟨(61/168), (51/140)⟩, ⟨(-73661/50000), (-76753/100000)⟩, (10861/100000), (92401/100000), (189/500), (28187/50000), (10861/100000), (1183/12500), (780887031541/700000000000), ⟨(4808919693/10000000000), (4886944847/10000000000)⟩, ⟨(-359977244374867/500000000000000), (-369099013196829/1000000000000000)⟩⟩,
   [⟨⟨(61/168), (51/140)⟩, [strip305Cell0, strip305Cell1]⟩]⟩

theorem strip305Box0_checked : strip305Box0.check 15 = true := by decide +kernel

def strip305Box1 : CountCover :=
  ⟨⟨⟨(61/168), (51/140)⟩, ⟨(-38377/50000), (40427/100000)⟩, (14097/100000), (90141/100000), (20053/50000), (59583/100000), (14097/100000), (1223/10000), (780887031541/700000000000), ⟨(4808919693/10000000000), (2454483819/5000000000)⟩, ⟨(-94195725521763/250000000000000), (99227417350713/500000000000000)⟩⟩,
   [⟨⟨(61/168), (611/1680)⟩, [strip305Cell2, strip305Cell3, strip305Cell5, strip305Cell6, strip305Cell7]⟩,
    ⟨⟨(611/1680), (51/140)⟩, [strip305Cell2, strip305Cell4, strip305Cell5, strip305Cell6, strip305Cell7]⟩]⟩

theorem strip305Box1_checked : strip305Box1.check 15 = true := by decide +kernel

def strip305Box2 : CountCover :=
  ⟨⟨⟨(61/168), (51/140)⟩, ⟨(20213/50000), (104179/100000)⟩, (7979/100000), (94333/100000), (6921/20000), (26583/50000), (7979/100000), (7019/100000), (780887031541/700000000000), ⟨(4808919693/10000000000), (4867247333/10000000000)⟩, ⟨(97202693754609/500000000000000), (507064959904607/1000000000000000)⟩⟩,
   [⟨⟨(61/168), (51/140)⟩, [strip305Cell8]⟩]⟩

theorem strip305Box2_checked : strip305Box2.check 15 = true := by decide +kernel

def strip305Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip305Box0, strip305Box0_checked⟩,
   ⟨strip305Box1, strip305Box1_checked⟩,
   ⟨strip305Box2, strip305Box2_checked⟩]

end Sharp.Step15.CountPlacement
