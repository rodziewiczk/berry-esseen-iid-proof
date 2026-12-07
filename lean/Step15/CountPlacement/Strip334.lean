module

public import Step15.Cover.Strip334

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip334Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(167/420), (67/168)⟩, ⟨0, (1/2)⟩, strip334From0.certified 0 (by decide +kernel)⟩

def strip334Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(167/420), (67/168)⟩, ⟨(-1/2), 0⟩, strip334From0.certified 1 (by decide +kernel)⟩

def strip334Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(167/420), (67/168)⟩, ⟨(-1/2), 0⟩, strip334From0.certified 2 (by decide +kernel)⟩

def strip334Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(167/420), (67/168)⟩, ⟨0, (1/2)⟩, strip334From0.certified 3 (by decide +kernel)⟩

def strip334Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(167/420), (67/168)⟩, ⟨0, (1/2)⟩, strip334From0.certified 4 (by decide +kernel)⟩

def strip334Box0 : CountCover :=
  ⟨⟨⟨(167/420), (67/168)⟩, ⟨(-3629/3125), (-15209/20000)⟩, (4803/100000), (96353/100000), (16007/50000), (22879/50000), (4803/100000), (4721/100000), (357152507189/336000000000), ⟨(4894059057/10000000000), (2464561257/5000000000)⟩, ⟨(-8943892801653/15625000000000), (-74433744197913/200000000000000)⟩⟩,
   [⟨⟨(167/420), (67/168)⟩, [strip334Cell0, strip334Cell1]⟩]⟩

theorem strip334Box0_checked : strip334Box0.check 15 = true := by decide +kernel

def strip334Box1 : CountCover :=
  ⟨⟨⟨(167/420), (67/168)⟩, ⟨(-38023/50000), (40899/100000)⟩, (9399/100000), (2327/2500), (1447/4000), (6369/12500), (9399/100000), (2303/25000), (357152507189/336000000000), ⟨(4894059057/10000000000), (124002643/250000000)⟩, ⟨(-4714952494789/12500000000000), (5071584096057/25000000000000)⟩⟩,
   [⟨⟨(167/420), (67/168)⟩, [strip334Cell2, strip334Cell3]⟩]⟩

theorem strip334Box1_checked : strip334Box1.check 15 = true := by decide +kernel

def strip334Box2 : CountCover :=
  ⟨⟨⟨(167/420), (67/168)⟩, ⟨(20449/50000), (44269/50000)⟩, (203/4000), (24031/25000), (7969/25000), (22903/50000), (203/4000), (2499/50000), (357152507189/336000000000), ⟨(4894059057/10000000000), (4930961579/10000000000)⟩, ⟨(100078613656593/500000000000000), (218288738140751/500000000000000)⟩⟩,
   [⟨⟨(167/420), (67/168)⟩, [strip334Cell4]⟩]⟩

theorem strip334Box2_checked : strip334Box2.check 15 = true := by decide +kernel

def strip334Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip334Box0, strip334Box0_checked⟩,
   ⟨strip334Box1, strip334Box1_checked⟩,
   ⟨strip334Box2, strip334Box2_checked⟩]

end Sharp.Step15.CountPlacement
