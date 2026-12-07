module

public import Eighteen.Cover.Strip224

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip224Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(4/15), (15/56)⟩, ⟨(-5/8), (-1/2)⟩, strip224From0.certified 0 (by decide +kernel)⟩

def strip224Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(4/15), (15/56)⟩, ⟨(-1/2), (-3/8)⟩, strip224From0.certified 1 (by decide +kernel)⟩

def strip224Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(4/15), (449/1680)⟩, ⟨(-3/8), (-5/16)⟩, strip224From0.certified 2 (by decide +kernel)⟩

def strip224Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(449/1680), (15/56)⟩, ⟨(-3/8), (-5/16)⟩, strip224From0.certified 3 (by decide +kernel)⟩

def strip224Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(4/15), (449/1680)⟩, ⟨(-5/16), (-1/4)⟩, strip224From0.certified 4 (by decide +kernel)⟩

def strip224Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(449/1680), (15/56)⟩, ⟨(-5/16), (-1/4)⟩, strip224From0.certified 5 (by decide +kernel)⟩

def strip224Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(4/15), (15/56)⟩, ⟨(-1/4), 0⟩, strip224From0.certified 6 (by decide +kernel)⟩

def strip224Box0 : CountCover :=
  ⟨⟨⟨(4/15), (15/56)⟩, ⟨(-9751/12500), (30963/100000)⟩, (25787/100000), (87399/100000), (6763/12500), (39387/50000), (25787/100000), (3747/25000), (1254563858642485730545564351768059158915040503855608279939/939820393933494696691233193006925137726311438996800000000), ⟨(4422166387/10000000000), (4587328253/10000000000)⟩, ⟨(-44731037795003/125000000000000), (142037444697639/1000000000000000)⟩⟩,
   [⟨⟨(4/15), (449/1680)⟩, [strip224Cell0, strip224Cell1, strip224Cell2, strip224Cell4, strip224Cell6]⟩,
    ⟨⟨(449/1680), (15/56)⟩, [strip224Cell0, strip224Cell1, strip224Cell3, strip224Cell5, strip224Cell6]⟩]⟩

theorem strip224Box0_checked : strip224Box0.check 18 = true := by decide +kernel

def strip224Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip224Box0, strip224Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
