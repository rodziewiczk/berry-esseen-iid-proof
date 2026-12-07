module

public import Seventeen.Cover.Strip243

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip243Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(81/280), (61/210)⟩, ⟨(1/8), (3/16)⟩, strip243From0.certified 0 (by decide +kernel)⟩

def strip243Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(81/280), (61/210)⟩, ⟨(-13/16), (-3/4)⟩, strip243From0.certified 1 (by decide +kernel)⟩

def strip243Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(81/280), (61/210)⟩, ⟨(-3/4), (-1/2)⟩, strip243From0.certified 2 (by decide +kernel)⟩

def strip243Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(81/280), (61/210)⟩, ⟨(-1/2), 0⟩, strip243From0.certified 3 (by decide +kernel)⟩

def strip243Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(81/280), (61/210)⟩, ⟨(-1/2), (-1/4)⟩, strip243From0.certified 4 (by decide +kernel)⟩

def strip243Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(81/280), (61/210)⟩, ⟨(-1/4), 0⟩, strip243From0.certified 5 (by decide +kernel)⟩

def strip243Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(81/280), (61/210)⟩, ⟨0, (1/4)⟩, strip243From0.certified 6 (by decide +kernel)⟩

def strip243Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(81/280), (61/210)⟩, ⟨0, (1/2)⟩, strip243From0.certified 7 (by decide +kernel)⟩

def strip243Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(81/280), (61/210)⟩, ⟨(-1/2), 0⟩, strip243From0.certified 8 (by decide +kernel)⟩

def strip243Box0 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(-10321/6250), (-76213/100000)⟩, (4147/25000), (91177/100000), (1404/3125), (70711/100000), (4147/25000), (10687/100000), (29117935962590638035333219947112662061028160698176667/22696607158215207493758750476942091743511862500000000), ⟨(4534307993/10000000000), (4646045849/10000000000)⟩, ⟨(-47951839207529/62500000000000), (-345573215070509/1000000000000000)⟩⟩,
   [⟨⟨(81/280), (61/210)⟩, [strip243Cell0, strip243Cell1, strip243Cell2, strip243Cell3]⟩]⟩

theorem strip243Box0_checked : strip243Box0.check 17 = true := by decide +kernel

def strip243Box1 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(-38107/50000), (877/2500)⟩, (3983/20000), (44663/50000), (2369/5000), (36069/50000), (3983/20000), (807/6250), (31425389004338662378874562915223849841699484916811315318709337/24552726050874461894181931594522844942193933250039987500000000), ⟨(4534307993/10000000000), (4667059879/10000000000)⟩, ⟨(-177847650809053/500000000000000), (4093011513883/25000000000000)⟩⟩,
   [⟨⟨(81/280), (61/210)⟩, [strip243Cell4, strip243Cell5, strip243Cell6]⟩]⟩

theorem strip243Box1_checked : strip243Box1.check 17 = true := by decide +kernel

def strip243Box2 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(35079/100000), (66113/50000)⟩, (161/1250), (931/1000), (20533/50000), (33439/50000), (161/1250), (21/250), (37478571318787321240218640393533251652585425953709/29115461227376618178122195861337180558037500000000), ⟨(4534307993/10000000000), (4622512779/10000000000)⟩, ⟨(159058990086447/1000000000000000), (305608187358027/500000000000000)⟩⟩,
   [⟨⟨(81/280), (61/210)⟩, [strip243Cell7, strip243Cell8]⟩]⟩

theorem strip243Box2_checked : strip243Box2.check 17 = true := by decide +kernel

def strip243Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip243Box0, strip243Box0_checked⟩,
   ⟨strip243Box1, strip243Box1_checked⟩,
   ⟨strip243Box2, strip243Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
