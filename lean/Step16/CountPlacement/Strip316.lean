module

public import Step16.Cover.Strip316

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip316Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(79/210), (317/840)⟩, ⟨0, (1/2)⟩, strip316From0.certified 0 (by decide +kernel)⟩

def strip316Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(79/210), (317/840)⟩, ⟨(-1/2), 0⟩, strip316From0.certified 1 (by decide +kernel)⟩

def strip316Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(79/210), (317/840)⟩, ⟨0, (1/2)⟩, strip316From0.certified 2 (by decide +kernel)⟩

def strip316Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(79/210), (317/840)⟩, ⟨0, (1/2)⟩, strip316From0.certified 3 (by decide +kernel)⟩

def strip316Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(188179321759237/500000000000000), (317/840)⟩, ⟨(-1/2), 0⟩, strip316From0.certified 4 (by decide +kernel)⟩

def strip316Box0 : CountCover :=
  ⟨⟨⟨(79/210), (317/840)⟩, ⟨(-143073/100000), (7523/20000)⟩, (271/2500), (92703/100000), (18333/50000), (26661/50000), (271/2500), (9861/100000), (9185695146203/8400000000000), ⟨(302767961/625000000), (2458350917/5000000000)⟩, ⟨(-351723640747941/500000000000000), (18494173948591/100000000000000)⟩⟩,
   [⟨⟨(79/210), (317/840)⟩, [strip316Cell0, strip316Cell1, strip316Cell2]⟩]⟩

theorem strip316Box0_checked : strip316Box0.check 16 = true := by decide +kernel

def strip316Box1 : CountCover :=
  ⟨⟨⟨(79/210), (317/840)⟩, ⟨(18807/50000), (24443/25000)⟩, (6901/100000), (95311/100000), (33111/100000), (24957/50000), (6901/100000), (6349/100000), (9185695146203/8400000000000), ⟨(302767961/625000000), (611450241/1250000000)⟩, ⟨(5694157042527/31250000000000), (14945678240763/31250000000000)⟩⟩,
   [⟨⟨(79/210), (188179321759237/500000000000000)⟩, [strip316Cell3]⟩,
    ⟨⟨(188179321759237/500000000000000), (317/840)⟩, [strip316Cell3, strip316Cell4]⟩]⟩

theorem strip316Box1_checked : strip316Box1.check 16 = true := by decide +kernel

def strip316Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip316Box0, strip316Box0_checked⟩,
   ⟨strip316Box1, strip316Box1_checked⟩]

end Sharp.Step16.CountPlacement
