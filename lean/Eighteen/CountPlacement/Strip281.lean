module

public import Eighteen.Cover.Strip281

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip281Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(281/840), (376587650280131/1125000000000000)⟩, ⟨0, (1/4)⟩, strip281From0.certified 0 (by decide +kernel)⟩

def strip281Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(281/840), (47/140)⟩, ⟨(1/4), (1/2)⟩, strip281From0.certified 1 (by decide +kernel)⟩

def strip281Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(281/840), (47/140)⟩, ⟨(-1/2), 0⟩, strip281From0.certified 2 (by decide +kernel)⟩

def strip281Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(281/840), (47/140)⟩, ⟨0, (1/4)⟩, strip281From0.certified 3 (by decide +kernel)⟩

def strip281Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(281/840), (47/140)⟩, ⟨(1/4), (1/2)⟩, strip281From0.certified 4 (by decide +kernel)⟩

def strip281Cell5 : CountRectangle :=
  ⟨5, 7, ⟨(281/840), (47/140)⟩, ⟨(-1/2), 0⟩, strip281From0.certified 5 (by decide +kernel)⟩

def strip281Box0 : CountCover :=
  ⟨⟨⟨(281/840), (47/140)⟩, ⟨(-80719/50000), (24137/20000)⟩, (13837/100000), (9233/10000), (38501/100000), (30093/50000), (13837/100000), (5423/50000), (821163124249/700000000000), ⟨(29488983/62500000), (600387149/1250000000)⟩, ⟨(-48462650280131/62500000000000), (14491544615413/25000000000000)⟩⟩,
   [⟨⟨(281/840), (376587650280131/1125000000000000)⟩, [strip281Cell0, strip281Cell1, strip281Cell2, strip281Cell3, strip281Cell4, strip281Cell5]⟩,
    ⟨⟨(376587650280131/1125000000000000), (47/140)⟩, [strip281Cell1, strip281Cell2, strip281Cell3, strip281Cell4, strip281Cell5]⟩]⟩

theorem strip281Box0_checked : strip281Box0.check 18 = true := by decide +kernel

def strip281Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip281Box0, strip281Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
