module

public import Seventeen.Cover.Strip377

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip377Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(377/840), (9/20)⟩, ⟨0, (1/2)⟩, strip377From0.certified 0 (by decide +kernel)⟩

def strip377Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(377/840), (9/20)⟩, ⟨(-1/2), 0⟩, strip377From0.certified 1 (by decide +kernel)⟩

def strip377Box0 : CountCover :=
  ⟨⟨⟨(377/840), (9/20)⟩, ⟨(-84471/100000), (13831/20000)⟩, (13/400), (97799/100000), (3811/12500), (3539/10000), (299/10000), (13/400), (20301763867/20000000000), ⟨(62171579/125000000), (4994114183/10000000000)⟩, ⟨(-421857819152193/1000000000000000), (69073593265073/200000000000000)⟩⟩,
   [⟨⟨(377/840), (9/20)⟩, [strip377Cell0, strip377Cell1]⟩]⟩

theorem strip377Box0_checked : strip377Box0.check 17 = true := by decide +kernel

def strip377Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip377Box0, strip377Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
