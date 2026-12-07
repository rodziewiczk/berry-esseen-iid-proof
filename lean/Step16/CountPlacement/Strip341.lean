module

public import Step16.Cover.Strip341

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip341Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(341/840), (57/140)⟩, ⟨(-1/2), 0⟩, strip341From0.certified 0 (by decide +kernel)⟩

def strip341Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(341/840), (57/140)⟩, ⟨0, (1/2)⟩, strip341From0.certified 1 (by decide +kernel)⟩

def strip341Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(341/840), (57/140)⟩, ⟨(-1/2), 0⟩, strip341From0.certified 2 (by decide +kernel)⟩

def strip341Box0 : CountCover :=
  ⟨⟨⟨(341/840), (57/140)⟩, ⟨(-7389/6250), (91023/100000)⟩, (3551/50000), (47459/50000), (16693/50000), (46199/100000), (177/2500), (3551/50000), (368481612833/350000000000), ⟨(306922123/625000000), (4957986497/10000000000)⟩, ⟨(-36634562226333/62500000000000), (451290804916431/1000000000000000)⟩⟩,
   [⟨⟨(341/840), (57/140)⟩, [strip341Cell0, strip341Cell1, strip341Cell2]⟩]⟩

theorem strip341Box0_checked : strip341Box0.check 16 = true := by decide +kernel

def strip341Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip341Box0, strip341Box0_checked⟩]

end Sharp.Step16.CountPlacement
