module

public import Seventeen.Cover.Strip316

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip316Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(79/210), (317/840)⟩, ⟨(-1/2), 0⟩, strip316From0.certified 0 (by decide +kernel)⟩

def strip316Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(79/210), (317/840)⟩, ⟨0, (1/2)⟩, strip316From0.certified 1 (by decide +kernel)⟩

def strip316Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(79/210), (317/840)⟩, ⟨(-1/2), 0⟩, strip316From0.certified 2 (by decide +kernel)⟩

def strip316Box0 : CountCover :=
  ⟨⟨⟨(79/210), (317/840)⟩, ⟨(-136379/100000), (51363/50000)⟩, (9761/100000), (18751/20000), (218/625), (51437/100000), (9761/100000), (557/6250), (9185695146203/8400000000000), ⟨(302767961/625000000), (245309159/500000000)⟩, ⟨(-33455017795261/50000000000000), (12599814333717/25000000000000)⟩⟩,
   [⟨⟨(79/210), (317/840)⟩, [strip316Cell0, strip316Cell1, strip316Cell2]⟩]⟩

theorem strip316Box0_checked : strip316Box0.check 17 = true := by decide +kernel

def strip316Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip316Box0, strip316Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
