module

public import Step15.Cover.Strip335

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip335Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(67/168), (2/5)⟩, ⟨0, (1/2)⟩, strip335From0.certified 0 (by decide +kernel)⟩

def strip335Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(67/168), (2/5)⟩, ⟨(-1/2), 0⟩, strip335From0.certified 1 (by decide +kernel)⟩

def strip335Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(67/168), (2/5)⟩, ⟨(-1/2), 0⟩, strip335From0.certified 2 (by decide +kernel)⟩

def strip335Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(67/168), (2/5)⟩, ⟨0, (1/2)⟩, strip335From0.certified 3 (by decide +kernel)⟩

def strip335Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(67/168), (2/5)⟩, ⟨0, (1/2)⟩, strip335From0.certified 4 (by decide +kernel)⟩

def strip335Box0 : CountCover :=
  ⟨⟨⟨(67/168), (2/5)⟩, ⟨(-114903/100000), (-15209/20000)⟩, (2311/50000), (48239/50000), (6371/20000), (4541/10000), (2311/50000), (4557/100000), (53072277757/50000000000), ⟨(4896534361/10000000000), (2465163957/5000000000)⟩, ⟨(-283254734151171/500000000000000), (-74471391096449/200000000000000)⟩⟩,
   [⟨⟨(67/168), (2/5)⟩, [strip335Cell0, strip335Cell1]⟩]⟩

theorem strip335Box0_checked : strip335Box0.check 15 = true := by decide +kernel

def strip335Box1 : CountCover :=
  ⟨⟨⟨(67/168), (2/5)⟩, ⟨(-38023/50000), (40899/100000)⟩, (8983/100000), (93337/100000), (35643/100000), (50161/100000), (8983/100000), (276/3125), (53072277757/50000000000), ⟨(4896534361/10000000000), (991944891/2000000000)⟩, ⟨(-37716720590493/100000000000000), (40569554097009/200000000000000)⟩⟩,
   [⟨⟨(67/168), (2/5)⟩, [strip335Cell2, strip335Cell3]⟩]⟩

theorem strip335Box1_checked : strip335Box1.check 15 = true := by decide +kernel

def strip335Box2 : CountCover :=
  ⟨⟨⟨(67/168), (2/5)⟩, ⟨(20449/50000), (44027/50000)⟩, (499/10000), (4809/5000), (1987/6250), (1823/4000), (499/10000), (4933/100000), (53072277757/50000000000), ⟨(4896534361/10000000000), (4932815289/10000000000)⟩, ⟨(100129231148089/500000000000000), (217177058728803/500000000000000)⟩⟩,
   [⟨⟨(67/168), (2/5)⟩, [strip335Cell4]⟩]⟩

theorem strip335Box2_checked : strip335Box2.check 15 = true := by decide +kernel

def strip335Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip335Box0, strip335Box0_checked⟩,
   ⟨strip335Box1, strip335Box1_checked⟩,
   ⟨strip335Box2, strip335Box2_checked⟩]

end Sharp.Step15.CountPlacement
