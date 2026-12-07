module

public import Eighteen.Cover.Strip223

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip223Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(223/840), (4/15)⟩, ⟨(-5/8), (-1/2)⟩, strip223From0.certified 0 (by decide +kernel)⟩

def strip223Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(223/840), (4/15)⟩, ⟨(-1/2), (-3/8)⟩, strip223From0.certified 1 (by decide +kernel)⟩

def strip223Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(223/840), (149/560)⟩, ⟨(-3/8), (-5/16)⟩, strip223From0.certified 2 (by decide +kernel)⟩

def strip223Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(149/560), (4/15)⟩, ⟨(-3/8), (-5/16)⟩, strip223From0.certified 3 (by decide +kernel)⟩

def strip223Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(223/840), (149/560)⟩, ⟨(-5/16), (-1/4)⟩, strip223From0.certified 4 (by decide +kernel)⟩

def strip223Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(149/560), (4/15)⟩, ⟨(-5/16), (-1/4)⟩, strip223From0.certified 5 (by decide +kernel)⟩

def strip223Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(223/840), (4/15)⟩, ⟨(-1/4), 0⟩, strip223From0.certified 6 (by decide +kernel)⟩

def strip223Box0 : CountCover :=
  ⟨⟨⟨(223/840), (4/15)⟩, ⟨(-9751/12500), (30963/100000)⟩, (12917/50000), (87399/100000), (6789/12500), (79047/100000), (12917/50000), (14959/100000), (1163305076670387945708442190253804101882807433/869123495033401181582189634130154199250000000), ⟨(2207932193/5000000000), (2290784679/5000000000)⟩, ⟨(-22337441404929/62500000000000), (70929566015877/500000000000000)⟩⟩,
   [⟨⟨(223/840), (149/560)⟩, [strip223Cell0, strip223Cell1, strip223Cell2, strip223Cell4, strip223Cell6]⟩,
    ⟨⟨(149/560), (4/15)⟩, [strip223Cell0, strip223Cell1, strip223Cell3, strip223Cell5, strip223Cell6]⟩]⟩

theorem strip223Box0_checked : strip223Box0.check 18 = true := by decide +kernel

def strip223Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip223Box0, strip223Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
