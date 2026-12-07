module

public import Seventeen.Cover.Strip257

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip257Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(257/840), (43/140)⟩, ⟨(1/4), (1/2)⟩, strip257From0.certified 0 (by decide +kernel)⟩

def strip257Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(257/840), (43/140)⟩, ⟨(-1/2), 0⟩, strip257From0.certified 1 (by decide +kernel)⟩

def strip257Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(257/840), (43/140)⟩, ⟨(-1/2), 0⟩, strip257From0.certified 2 (by decide +kernel)⟩

def strip257Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(257/840), (43/140)⟩, ⟨0, (1/16)⟩, strip257From0.certified 3 (by decide +kernel)⟩

def strip257Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(257/840), (103/336)⟩, ⟨(1/16), (1/8)⟩, strip257From0.certified 4 (by decide +kernel)⟩

def strip257Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(103/336), (43/140)⟩, ⟨(1/16), (1/8)⟩, strip257From0.certified 5 (by decide +kernel)⟩

def strip257Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(257/840), (103/336)⟩, ⟨(1/8), (3/16)⟩, strip257From0.certified 6 (by decide +kernel)⟩

def strip257Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(103/336), (43/140)⟩, ⟨(1/8), (3/16)⟩, strip257From0.certified 7 (by decide +kernel)⟩

def strip257Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(257/840), (43/140)⟩, ⟨(-13/16), (-3/4)⟩, strip257From0.certified 8 (by decide +kernel)⟩

def strip257Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(257/840), (43/140)⟩, ⟨(-3/4), (-1/2)⟩, strip257From0.certified 9 (by decide +kernel)⟩

def strip257Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(257/840), (43/140)⟩, ⟨0, (1/2)⟩, strip257From0.certified 10 (by decide +kernel)⟩

def strip257Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(257/840), (43/140)⟩, ⟨(-1/2), 0⟩, strip257From0.certified 11 (by decide +kernel)⟩

def strip257Box0 : CountCover :=
  ⟨⟨⟨(257/840), (43/140)⟩, ⟨(-19999/12500), (-9459/12500)⟩, (449/3125), (46033/50000), (41469/100000), (33009/50000), (449/3125), (501/5000), (73482947253759312520127281944742296178257423836435217/59167357367999759123648263081810544218580300000000000), ⟨(4608096369/10000000000), (470380577/1000000000)⟩, ⟨(-9407141159423/12500000000000), (-43587983554371/125000000000000)⟩⟩,
   [⟨⟨(257/840), (43/140)⟩, [strip257Cell0, strip257Cell1]⟩]⟩

theorem strip257Box0_checked : strip257Box0.check 17 = true := by decide +kernel

def strip257Box1 : CountCover :=
  ⟨⟨⟨(257/840), (43/140)⟩, ⟨(-75673/100000), (443/1250)⟩, (8823/50000), (90241/100000), (21827/50000), (67741/100000), (8823/50000), (6121/50000), (364256672029106157713492662066465161127506592641094122207/293819900375632416479286240800749429560510949580000000000), ⟨(4608096369/10000000000), (1181064463/2500000000)⟩, ⟨(-89374691108599/250000000000000), (523211557109/3125000000000)⟩⟩,
   [⟨⟨(257/840), (103/336)⟩, [strip257Cell2, strip257Cell3, strip257Cell4, strip257Cell6, strip257Cell8, strip257Cell9]⟩,
    ⟨⟨(103/336), (43/140)⟩, [strip257Cell2, strip257Cell3, strip257Cell5, strip257Cell7, strip257Cell8, strip257Cell9]⟩]⟩

theorem strip257Box1_checked : strip257Box1.check 17 = true := by decide +kernel

def strip257Box2 : CountCover :=
  ⟨⟨⟨(257/840), (43/140)⟩, ⟨(35439/100000), (121883/100000)⟩, (549/5000), (93859/100000), (18901/50000), (62547/100000), (549/5000), (7757/100000), (178947989998729561533980516762776391322184764736203/143843856493198704322443588257079521431075000000000), ⟨(4608096369/10000000000), (2341286751/5000000000)⟩, ⟨(163306327220991/1000000000000000), (285363053072133/500000000000000)⟩⟩,
   [⟨⟨(257/840), (43/140)⟩, [strip257Cell10, strip257Cell11]⟩]⟩

theorem strip257Box2_checked : strip257Box2.check 17 = true := by decide +kernel

def strip257Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip257Box0, strip257Box0_checked⟩,
   ⟨strip257Box1, strip257Box1_checked⟩,
   ⟨strip257Box2, strip257Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
