module

public import Step16.Cover.Strip294

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip294Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(7/20), (59/168)⟩, ⟨(-1/2), 0⟩, strip294From0.certified 0 (by decide +kernel)⟩

def strip294Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(7/20), (59/168)⟩, ⟨0, (1/2)⟩, strip294From0.certified 1 (by decide +kernel)⟩

def strip294Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(7/20), (589/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip294From0.certified 2 (by decide +kernel)⟩

def strip294Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(589/1680), (59/168)⟩, ⟨(-25/32), (-3/4)⟩, strip294From0.certified 3 (by decide +kernel)⟩

def strip294Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(7/20), (59/168)⟩, ⟨(-3/4), (-1/2)⟩, strip294From0.certified 4 (by decide +kernel)⟩

def strip294Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(7/20), (59/168)⟩, ⟨(-1/2), (-1/4)⟩, strip294From0.certified 5 (by decide +kernel)⟩

def strip294Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(7/20), (59/168)⟩, ⟨(-1/4), 0⟩, strip294From0.certified 6 (by decide +kernel)⟩

def strip294Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(7/20), (59/168)⟩, ⟨(-1/2), 0⟩, strip294From0.certified 7 (by decide +kernel)⟩

def strip294Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(7/20), (59/168)⟩, ⟨0, (1/2)⟩, strip294From0.certified 8 (by decide +kernel)⟩

def strip294Box0 : CountCover :=
  ⟨⟨⟨(7/20), (59/168)⟩, ⟨(-74367/50000), (-9503/12500)⟩, (11313/100000), (23183/25000), (37517/100000), (28803/50000), (11313/100000), (377/4000), (957808110673/840000000000), ⟨(4769696007/10000000000), (4846920163/10000000000)⟩, ⟨(-360450911761821/500000000000000), (-45326421154521/125000000000000)⟩⟩,
   [⟨⟨(7/20), (59/168)⟩, [strip294Cell0, strip294Cell1]⟩]⟩

theorem strip294Box0_checked : strip294Box0.check 16 = true := by decide +kernel

def strip294Box1 : CountCover :=
  ⟨⟨⟨(7/20), (59/168)⟩, ⟨(-3041/4000), (36937/100000)⟩, (9293/50000), (22041/25000), (44103/100000), (65133/100000), (9293/50000), (191/1250), (957808110673/840000000000), ⟨(4769696007/10000000000), (76462303/156250000)⟩, ⟨(-232521863423/625000000000), (2824288085911/15625000000000)⟩⟩,
   [⟨⟨(7/20), (589/1680)⟩, [strip294Cell2, strip294Cell4, strip294Cell5, strip294Cell6]⟩,
    ⟨⟨(589/1680), (59/168)⟩, [strip294Cell3, strip294Cell4, strip294Cell5, strip294Cell6]⟩]⟩

theorem strip294Box1_checked : strip294Box1.check 16 = true := by decide +kernel

def strip294Box2 : CountCover :=
  ⟨⟨⟨(7/20), (59/168)⟩, ⟨(4617/12500), (10689/10000)⟩, (4309/50000), (94381/100000), (8659/25000), (54873/100000), (4309/50000), (227/3125), (957808110673/840000000000), ⟨(4769696007/10000000000), (4829513181/10000000000)⟩, ⟨(22021686464319/125000000000000), (51622666391709/100000000000000)⟩⟩,
   [⟨⟨(7/20), (59/168)⟩, [strip294Cell7, strip294Cell8]⟩]⟩

theorem strip294Box2_checked : strip294Box2.check 16 = true := by decide +kernel

def strip294Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip294Box0, strip294Box0_checked⟩,
   ⟨strip294Box1, strip294Box1_checked⟩,
   ⟨strip294Box2, strip294Box2_checked⟩]

end Sharp.Step16.CountPlacement
