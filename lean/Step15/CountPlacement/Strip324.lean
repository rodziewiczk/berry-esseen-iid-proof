module

public import Step15.Cover.Strip324

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip324Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(27/70), (65/168)⟩, ⟨0, (1/2)⟩, strip324From0.certified 0 (by decide +kernel)⟩

def strip324Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(27/70), (65/168)⟩, ⟨0, (1/2)⟩, strip324From0.certified 1 (by decide +kernel)⟩

def strip324Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(27/70), (65/168)⟩, ⟨(-1/2), 0⟩, strip324From0.certified 2 (by decide +kernel)⟩

def strip324Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(966511366755321/2500000000000000), (65/168)⟩, ⟨0, (1/2)⟩, strip324From0.certified 3 (by decide +kernel)⟩

def strip324Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(27/70), (96700959888059/250000000000000)⟩, ⟨(-1/2), 0⟩, strip324From0.certified 4 (by decide +kernel)⟩

def strip324Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(27/70), (65/168)⟩, ⟨0, (1/2)⟩, strip324From0.certified 5 (by decide +kernel)⟩

def strip324Box0 : CountCover :=
  ⟨⟨⟨(27/70), (65/168)⟩, ⟨(-13513/10000), (-38197/50000)⟩, (3891/50000), (9439/10000), (35461/100000), (25479/50000), (3891/50000), (7319/100000), (1812938133203/1680000000000), ⟨(1216908931/2500000000), (307711733/625000000)⟩, ⟨(-4158108648029/6250000000000), (-46482270437407/125000000000000)⟩⟩,
   [⟨⟨(27/70), (65/168)⟩, [strip324Cell0]⟩]⟩

theorem strip324Box0_checked : strip324Box0.check 15 = true := by decide +kernel

def strip324Box1 : CountCover :=
  ⟨⟨⟨(27/70), (65/168)⟩, ⟨(-15279/20000), (20333/50000)⟩, (1299/12500), (9239/10000), (18231/50000), (6583/12500), (1299/12500), (9797/100000), (1812938133203/1680000000000), ⟨(1216908931/2500000000), (4941026889/10000000000)⟩, ⟨(-75493949837031/200000000000000), (100465899734037/500000000000000)⟩⟩,
   [⟨⟨(27/70), (966511366755321/2500000000000000)⟩, [strip324Cell1, strip324Cell2]⟩,
    ⟨⟨(966511366755321/2500000000000000), (65/168)⟩, [strip324Cell1, strip324Cell2, strip324Cell3]⟩]⟩

theorem strip324Box1_checked : strip324Box1.check 15 = true := by decide +kernel

def strip324Box2 : CountCover :=
  ⟨⟨⟨(27/70), (65/168)⟩, ⟨(8133/20000), (23423/25000)⟩, (3001/50000), (23881/25000), (1631/5000), (48231/100000), (3001/50000), (713/12500), (1812938133203/1680000000000), ⟨(1216908931/2500000000), (245566081/500000000)⟩, ⟨(9897120335823/50000000000000), (5751894315263/12500000000000)⟩⟩,
   [⟨⟨(27/70), (96700959888059/250000000000000)⟩, [strip324Cell4, strip324Cell5]⟩,
    ⟨⟨(96700959888059/250000000000000), (65/168)⟩, [strip324Cell5]⟩]⟩

theorem strip324Box2_checked : strip324Box2.check 15 = true := by decide +kernel

def strip324Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip324Box0, strip324Box0_checked⟩,
   ⟨strip324Box1, strip324Box1_checked⟩,
   ⟨strip324Box2, strip324Box2_checked⟩]

end Sharp.Step15.CountPlacement
