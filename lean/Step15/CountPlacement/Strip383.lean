module

public import Step15.Cover.Strip383

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip383Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(383/840), (16/35)⟩, ⟨0, (1/2)⟩, strip383From0.certified 0 (by decide +kernel)⟩

def strip383Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(383/840), (16/35)⟩, ⟨(-1/2), 0⟩, strip383From0.certified 1 (by decide +kernel)⟩

def strip383Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(383/840), (16/35)⟩, ⟨0, (1/2)⟩, strip383From0.certified 2 (by decide +kernel)⟩

def strip383Box0 : CountCover :=
  ⟨⟨⟨(383/840), (16/35)⟩, ⟨(-82723/100000), (13793/20000)⟩, (1511/50000), (24431/25000), (31193/100000), (1401/4000), (683/25000), (1511/50000), (25276697819/25000000000), ⟨(2490280141/5000000000), (1250444751/2500000000)⟩, ⟨(-103440541136973/250000000000000), (17247384450543/50000000000000)⟩⟩,
   [⟨⟨(383/840), (16/35)⟩, [strip383Cell0, strip383Cell1, strip383Cell2]⟩]⟩

theorem strip383Box0_checked : strip383Box0.check 15 = true := by decide +kernel

def strip383Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip383Box0, strip383Box0_checked⟩]

end Sharp.Step15.CountPlacement
