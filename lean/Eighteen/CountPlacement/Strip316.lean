module

public import Eighteen.Cover.Strip316

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip316Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(79/210), (317/840)⟩, ⟨0, (1/2)⟩, strip316From0.certified 0 (by decide +kernel)⟩

def strip316Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(79/210), (317/840)⟩, ⟨(-1/2), 0⟩, strip316From0.certified 1 (by decide +kernel)⟩

def strip316Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(79/210), (317/840)⟩, ⟨0, (1/2)⟩, strip316From0.certified 2 (by decide +kernel)⟩

def strip316Box0 : CountCover :=
  ⟨⟨⟨(79/210), (317/840)⟩, ⟨(-66001/50000), (49641/50000)⟩, (453/5000), (47241/50000), (33649/100000), (25091/50000), (453/5000), (831/10000), (9185695146203/8400000000000), ⟨(302767961/625000000), (2449479039/5000000000)⟩, ⟨(-161668066053039/250000000000000), (121594588974999/250000000000000)⟩⟩,
   [⟨⟨(79/210), (317/840)⟩, [strip316Cell0, strip316Cell1, strip316Cell2]⟩]⟩

theorem strip316Box0_checked : strip316Box0.check 18 = true := by decide +kernel

def strip316Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip316Box0, strip316Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
