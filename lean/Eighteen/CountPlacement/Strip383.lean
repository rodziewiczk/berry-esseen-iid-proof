module

public import Eighteen.Cover.Strip383

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip383Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(383/840), (16/35)⟩, ⟨(-1/2), 0⟩, strip383From0.certified 0 (by decide +kernel)⟩

def strip383Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(383/840), (16/35)⟩, ⟨0, (1/2)⟩, strip383From0.certified 1 (by decide +kernel)⟩

def strip383Cell2 : CountRectangle :=
  ⟨2, 9, ⟨(383/840), (16/35)⟩, ⟨(-1/2), 0⟩, strip383From0.certified 2 (by decide +kernel)⟩

def strip383Box0 : CountCover :=
  ⟨⟨⟨(383/840), (16/35)⟩, ⟨(-78157/100000), (64999/100000)⟩, (1263/50000), (49179/50000), (936/3125), (33143/100000), (1161/50000), (1263/50000), (25276697819/25000000000), ⟨(2490280141/5000000000), (4995664107/10000000000)⟩, ⟨(-390446119610799/1000000000000000), (324713171290893/1000000000000000)⟩⟩,
   [⟨⟨(383/840), (16/35)⟩, [strip383Cell0, strip383Cell1, strip383Cell2]⟩]⟩

theorem strip383Box0_checked : strip383Box0.check 18 = true := by decide +kernel

def strip383Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip383Box0, strip383Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
