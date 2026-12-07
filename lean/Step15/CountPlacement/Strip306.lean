module

public import Step15.Cover.Strip306

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip306Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(51/140), (307/840)⟩, ⟨(-1/2), 0⟩, strip306From0.certified 0 (by decide +kernel)⟩

def strip306Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(51/140), (307/840)⟩, ⟨0, (1/2)⟩, strip306From0.certified 1 (by decide +kernel)⟩

def strip306Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(51/140), (307/840)⟩, ⟨0, (1/8)⟩, strip306From0.certified 2 (by decide +kernel)⟩

def strip306Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(51/140), (613/1680)⟩, ⟨(1/8), (3/16)⟩, strip306From0.certified 3 (by decide +kernel)⟩

def strip306Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(613/1680), (307/840)⟩, ⟨(1/8), (3/16)⟩, strip306From0.certified 4 (by decide +kernel)⟩

def strip306Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(51/140), (307/840)⟩, ⟨(3/16), (1/4)⟩, strip306From0.certified 5 (by decide +kernel)⟩

def strip306Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(51/140), (307/840)⟩, ⟨(1/4), (1/2)⟩, strip306From0.certified 6 (by decide +kernel)⟩

def strip306Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(51/140), (307/840)⟩, ⟨(-1/2), 0⟩, strip306From0.certified 7 (by decide +kernel)⟩

def strip306Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(51/140), (307/840)⟩, ⟨(-1/2), 0⟩, strip306From0.certified 8 (by decide +kernel)⟩

def strip306Box0 : CountCover :=
  ⟨⟨⟨(51/140), (307/840)⟩, ⟨(-73129/50000), (-76753/100000)⟩, (10487/100000), (579/625), (18707/50000), (13943/25000), (10487/100000), (459/5000), (779409913503/700000000000), ⟨(1203073233/2500000000), (2443842661/5000000000)⟩, ⟨(-178715769956269/250000000000000), (-92339479852449/250000000000000)⟩⟩,
   [⟨⟨(51/140), (307/840)⟩, [strip306Cell0, strip306Cell1]⟩]⟩

theorem strip306Box0_checked : strip306Box0.check 15 = true := by decide +kernel

def strip306Box1 : CountCover :=
  ⟨⟨⟨(51/140), (307/840)⟩, ⟨(-38377/50000), (40427/100000)⟩, (13877/100000), (90273/100000), (9971/25000), (59207/100000), (13877/100000), (378/3125), (779409913503/700000000000), ⟨(1203073233/2500000000), (1227687557/2500000000)⟩, ⟨(-47114965374989/125000000000000), (49631724866839/250000000000000)⟩⟩,
   [⟨⟨(51/140), (613/1680)⟩, [strip306Cell2, strip306Cell3, strip306Cell5, strip306Cell6, strip306Cell7]⟩,
    ⟨⟨(613/1680), (307/840)⟩, [strip306Cell2, strip306Cell4, strip306Cell5, strip306Cell6, strip306Cell7]⟩]⟩

theorem strip306Box1_checked : strip306Box1.check 15 = true := by decide +kernel

def strip306Box2 : CountCover :=
  ⟨⟨⟨(51/140), (307/840)⟩, ⟨(20213/50000), (103667/100000)⟩, (7879/100000), (94391/100000), (1379/4000), (52913/100000), (7879/100000), (871/12500), (779409913503/700000000000), ⟨(1203073233/2500000000), (973973329/2000000000)⟩, ⟨(24317719258629/125000000000000), (100968893097443/200000000000000)⟩⟩,
   [⟨⟨(51/140), (307/840)⟩, [strip306Cell8]⟩]⟩

theorem strip306Box2_checked : strip306Box2.check 15 = true := by decide +kernel

def strip306Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip306Box0, strip306Box0_checked⟩,
   ⟨strip306Box1, strip306Box1_checked⟩,
   ⟨strip306Box2, strip306Box2_checked⟩]

end Sharp.Step15.CountPlacement
