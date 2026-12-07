module

public import Step15.Cover.Strip344

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip344Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(43/105), (23/56)⟩, ⟨(-1/2), 0⟩, strip344From0.certified 0 (by decide +kernel)⟩

def strip344Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(43/105), (23/56)⟩, ⟨0, (1/2)⟩, strip344From0.certified 1 (by decide +kernel)⟩

def strip344Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(43/105), (23/56)⟩, ⟨0, (1/2)⟩, strip344From0.certified 2 (by decide +kernel)⟩

def strip344Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(43/105), (23/56)⟩, ⟨(-1/2), 0⟩, strip344From0.certified 3 (by decide +kernel)⟩

def strip344Box0 : CountCover :=
  ⟨⟨⟨(43/105), (23/56)⟩, ⟨(-1247/1000), (41541/100000)⟩, (3947/50000), (1177/1250), (7053/20000), (47993/100000), (487/6250), (3947/50000), (587296792963/560000000000), ⟨(1229364823/2500000000), (4972833477/10000000000)⟩, ⟨(-6201123345819/10000000000000), (206576475468057/1000000000000000)⟩⟩,
   [⟨⟨(43/105), (23/56)⟩, [strip344Cell0, strip344Cell1]⟩]⟩

theorem strip344Box0_checked : strip344Box0.check 15 = true := by decide +kernel

def strip344Box1 : CountCover :=
  ⟨⟨⟨(43/105), (23/56)⟩, ⟨(2077/5000), (20849/25000)⟩, (4229/100000), (24187/25000), (6241/20000), (43271/100000), (4161/100000), (4229/100000), (587296792963/560000000000), ⟨(1229364823/2500000000), (4948205681/10000000000)⟩, ⟨(2553390737371/12500000000000), (103165140243169/250000000000000)⟩⟩,
   [⟨⟨(43/105), (23/56)⟩, [strip344Cell2, strip344Cell3]⟩]⟩

theorem strip344Box1_checked : strip344Box1.check 15 = true := by decide +kernel

def strip344Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip344Box0, strip344Box0_checked⟩,
   ⟨strip344Box1, strip344Box1_checked⟩]

end Sharp.Step15.CountPlacement
