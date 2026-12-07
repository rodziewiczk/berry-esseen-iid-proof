module

public import Eighteen.Cover.Strip327

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip327Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(109/280), (41/105)⟩, ⟨0, (1/2)⟩, strip327From0.certified 0 (by decide +kernel)⟩

def strip327Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(109/280), (41/105)⟩, ⟨(-1/2), 0⟩, strip327From0.certified 1 (by decide +kernel)⟩

def strip327Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(109/280), (41/105)⟩, ⟨0, (1/2)⟩, strip327From0.certified 2 (by decide +kernel)⟩

def strip327Box0 : CountCover :=
  ⟨⟨⟨(109/280), (41/105)⟩, ⟨(-123463/100000), (18709/20000)⟩, (1569/20000), (23773/25000), (32731/100000), (23823/50000), (1569/20000), (751/10000), (563884889/525000000), ⟨(975176593/2000000000), (984607269/2000000000)⟩, ⟨(-121562567252547/200000000000000), (18421017395721/40000000000000)⟩⟩,
   [⟨⟨(109/280), (41/105)⟩, [strip327Cell0, strip327Cell1, strip327Cell2]⟩]⟩

theorem strip327Box0_checked : strip327Box0.check 18 = true := by decide +kernel

def strip327Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip327Box0, strip327Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
