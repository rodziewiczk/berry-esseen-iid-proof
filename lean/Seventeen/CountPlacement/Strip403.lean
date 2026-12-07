module

public import Seventeen.Cover.Strip403

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip403Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(403/840), (101/210)⟩, ⟨(-1/2), 0⟩, strip403From0.certified 0 (by decide +kernel)⟩

def strip403Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(403/840), (101/210)⟩, ⟨0, (1/2)⟩, strip403From0.certified 1 (by decide +kernel)⟩

def strip403Box0 : CountCover :=
  ⟨⟨⟨(403/840), (101/210)⟩, ⟨(-30443/50000), (54789/100000)⟩, (663/100000), (99521/100000), (3717/12500), (13693/50000), (617/100000), (663/100000), (70152510097/70000000000), ⟨(1248975629/2500000000), (1600087/3200000)⟩, ⟨(-48711448541/160000000000), (87667166643/320000000000)⟩⟩,
   [⟨⟨(403/840), (101/210)⟩, [strip403Cell0, strip403Cell1]⟩]⟩

theorem strip403Box0_checked : strip403Box0.check 17 = true := by decide +kernel

def strip403Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip403Box0, strip403Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
