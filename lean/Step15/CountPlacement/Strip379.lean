module

public import Step15.Cover.Strip379

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip379Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(379/840), (19/42)⟩, ⟨0, (1/2)⟩, strip379From0.certified 0 (by decide +kernel)⟩

def strip379Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(379/840), (19/42)⟩, ⟨(-1/2), 0⟩, strip379From0.certified 1 (by decide +kernel)⟩

def strip379Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(379/840), (19/42)⟩, ⟨(-1/2), 0⟩, strip379From0.certified 2 (by decide +kernel)⟩

def strip379Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(379/840), (19/42)⟩, ⟨0, (1/2)⟩, strip379From0.certified 3 (by decide +kernel)⟩

def strip379Box0 : CountCover :=
  ⟨⟨⟨(379/840), (19/42)⟩, ⟨(-21471/25000), (21347/50000)⟩, (677/20000), (19487/20000), (6259/20000), (18061/50000), (3087/100000), (677/20000), (141914912387/140000000000), ⟨(2488059637/5000000000), (4999890929/10000000000)⟩, ⟨(-107352658136559/250000000000000), (106732671661363/500000000000000)⟩⟩,
   [⟨⟨(379/840), (19/42)⟩, [strip379Cell0, strip379Cell1]⟩]⟩

theorem strip379Box0_checked : strip379Box0.check 15 = true := by decide +kernel

def strip379Box1 : CountCover :=
  ⟨⟨⟨(379/840), (19/42)⟩, ⟨(42693/100000), (33011/50000)⟩, (1501/100000), (19767/20000), (29823/100000), (33917/100000), (277/20000), (1501/100000), (141914912387/140000000000), ⟨(2488059637/5000000000), (4987314839/10000000000)⟩, ⟨(106222730082441/500000000000000), (164636250150229/500000000000000)⟩⟩,
   [⟨⟨(379/840), (19/42)⟩, [strip379Cell2, strip379Cell3]⟩]⟩

theorem strip379Box1_checked : strip379Box1.check 15 = true := by decide +kernel

def strip379Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip379Box0, strip379Box0_checked⟩,
   ⟨strip379Box1, strip379Box1_checked⟩]

end Sharp.Step15.CountPlacement
