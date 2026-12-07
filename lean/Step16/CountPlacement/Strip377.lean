module

public import Step16.Cover.Strip377

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip377Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(377/840), (9/20)⟩, ⟨(-1/2), 0⟩, strip377From0.certified 0 (by decide +kernel)⟩

def strip377Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(377/840), (9/20)⟩, ⟨0, (1/2)⟩, strip377From0.certified 1 (by decide +kernel)⟩

def strip377Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(377/840), (9/20)⟩, ⟨(-1/2), 0⟩, strip377From0.certified 2 (by decide +kernel)⟩

def strip377Box0 : CountCover :=
  ⟨⟨⟨(377/840), (9/20)⟩, ⟨(-42961/50000), (35209/50000)⟩, (3409/100000), (48783/50000), (6183/20000), (36011/100000), (3123/100000), (3409/100000), (20301763867/20000000000), ⟨(62171579/125000000), (999260977/2000000000)⟩, ⟨(-42929250832897/100000000000000), (35182979739193/100000000000000)⟩⟩,
   [⟨⟨(377/840), (9/20)⟩, [strip377Cell0, strip377Cell1, strip377Cell2]⟩]⟩

theorem strip377Box0_checked : strip377Box0.check 16 = true := by decide +kernel

def strip377Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip377Box0, strip377Box0_checked⟩]

end Sharp.Step16.CountPlacement
