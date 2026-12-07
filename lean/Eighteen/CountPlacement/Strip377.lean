module

public import Eighteen.Cover.Strip377

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip377Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(377/840), (9/20)⟩, ⟨(-1/2), 0⟩, strip377From0.certified 0 (by decide +kernel)⟩

def strip377Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(377/840), (9/20)⟩, ⟨0, (1/2)⟩, strip377From0.certified 1 (by decide +kernel)⟩

def strip377Box0 : CountCover :=
  ⟨⟨⟨(377/840), (9/20)⟩, ⟨(-20823/25000), (13627/20000)⟩, (3121/100000), (9799/10000), (30147/100000), (34881/100000), (2879/100000), (3121/100000), (20301763867/20000000000), ⟨(62171579/125000000), (4992333011/10000000000)⟩, ⟨(-103955350288053/250000000000000), (68030521940897/200000000000000)⟩⟩,
   [⟨⟨(377/840), (9/20)⟩, [strip377Cell0, strip377Cell1]⟩]⟩

theorem strip377Box0_checked : strip377Box0.check 18 = true := by decide +kernel

def strip377Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip377Box0, strip377Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
