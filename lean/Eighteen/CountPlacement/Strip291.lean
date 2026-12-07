module

public import Eighteen.Cover.Strip291

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip291Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(97/280), (43305290632981/125000000000000)⟩, ⟨0, (1/2)⟩, strip291From0.certified 0 (by decide +kernel)⟩

def strip291Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(97/280), (73/210)⟩, ⟨(-1/2), 0⟩, strip291From0.certified 1 (by decide +kernel)⟩

def strip291Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(97/280), (73/210)⟩, ⟨0, (1/4)⟩, strip291From0.certified 2 (by decide +kernel)⟩

def strip291Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(97/280), (73/210)⟩, ⟨(1/4), (1/2)⟩, strip291From0.certified 3 (by decide +kernel)⟩

def strip291Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(97/280), (73/210)⟩, ⟨(-1/2), 0⟩, strip291From0.certified 4 (by decide +kernel)⟩

def strip291Box0 : CountCover :=
  ⟨⟨⟨(97/280), (73/210)⟩, ⟨(-152279/100000), (113753/100000)⟩, (2447/20000), (93023/100000), (36703/100000), (14267/25000), (2447/20000), (1259/12500), (1204839759479/1050000000000), ⟨(47583171/100000000), (302061451/625000000)⟩, ⟨(-45997615696829/62500000000000), (34360396235603/62500000000000)⟩⟩,
   [⟨⟨(97/280), (43305290632981/125000000000000)⟩, [strip291Cell0, strip291Cell1, strip291Cell2, strip291Cell3, strip291Cell4]⟩,
    ⟨⟨(43305290632981/125000000000000), (73/210)⟩, [strip291Cell1, strip291Cell2, strip291Cell3, strip291Cell4]⟩]⟩

theorem strip291Box0_checked : strip291Box0.check 18 = true := by decide +kernel

def strip291Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip291Box0, strip291Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
