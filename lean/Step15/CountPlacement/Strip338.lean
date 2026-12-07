module

public import Step15.Cover.Strip338

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip338Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(169/420), (1512496795353131/3750000000000000)⟩, ⟨0, (1/2)⟩, strip338From0.certified 0 (by decide +kernel)⟩

def strip338Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(169/420), (113/280)⟩, ⟨(-1/2), 0⟩, strip338From0.certified 1 (by decide +kernel)⟩

def strip338Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(169/420), (113/280)⟩, ⟨(-1/2), 0⟩, strip338From0.certified 2 (by decide +kernel)⟩

def strip338Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(169/420), (113/280)⟩, ⟨0, (1/2)⟩, strip338From0.certified 3 (by decide +kernel)⟩

def strip338Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(169/420), (113/280)⟩, ⟨0, (1/2)⟩, strip338From0.certified 4 (by decide +kernel)⟩

def strip338Box0 : CountCover :=
  ⟨⟨⟨(169/420), (113/280)⟩, ⟨(-111467/100000), (-15209/20000)⟩, (33/800), (96823/100000), (6273/20000), (11099/25000), (33/800), (257/6250), (2959705872427/2800000000000), ⟨(2451889687/5000000000), (1233520193/2500000000)⟩, ⟨(-137496795353131/250000000000000), (-37290790249583/100000000000000)⟩⟩,
   [⟨⟨(169/420), (1512496795353131/3750000000000000)⟩, [strip338Cell0, strip338Cell1]⟩,
    ⟨⟨(1512496795353131/3750000000000000), (113/280)⟩, [strip338Cell1]⟩]⟩

theorem strip338Box0_checked : strip338Box0.check 15 = true := by decide +kernel

def strip338Box1 : CountCover :=
  ⟨⟨⟨(169/420), (113/280)⟩, ⟨(-38023/50000), (40899/100000)⟩, (2031/25000), (46933/50000), (6923/20000), (24223/50000), (2031/25000), (4043/50000), (2959705872427/2800000000000), ⟨(2451889687/5000000000), (4961023389/10000000000)⟩, ⟨(-188632992319947/500000000000000), (202900895586711/1000000000000000)⟩⟩,
   [⟨⟨(169/420), (113/280)⟩, [strip338Cell2, strip338Cell3]⟩]⟩

theorem strip338Box1_checked : strip338Box1.check 15 = true := by decide +kernel

def strip338Box2 : CountCover :=
  ⟨⟨⟨(169/420), (113/280)⟩, ⟨(20449/50000), (43277/50000)⟩, (1183/25000), (96353/100000), (31617/100000), (11203/25000), (1183/25000), (4723/100000), (2959705872427/2800000000000), ⟨(2451889687/5000000000), (24690899/50000000)⟩, ⟨(50138692209463/250000000000000), (1068548036023/2500000000000)⟩⟩,
   [⟨⟨(169/420), (113/280)⟩, [strip338Cell4]⟩]⟩

theorem strip338Box2_checked : strip338Box2.check 15 = true := by decide +kernel

def strip338Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip338Box0, strip338Box0_checked⟩,
   ⟨strip338Box1, strip338Box1_checked⟩,
   ⟨strip338Box2, strip338Box2_checked⟩]

end Sharp.Step15.CountPlacement
