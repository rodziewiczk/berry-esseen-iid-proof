module

public import Step15.Cover.Strip362

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip362Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(181/420), (121/280)⟩, ⟨(-1/2), 0⟩, strip362From0.certified 0 (by decide +kernel)⟩

def strip362Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(181/420), (121/280)⟩, ⟨0, (1/2)⟩, strip362From0.certified 1 (by decide +kernel)⟩

def strip362Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(181/420), (121/280)⟩, ⟨(-1/2), 0⟩, strip362From0.certified 2 (by decide +kernel)⟩

def strip362Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(181/420), (121/280)⟩, ⟨(-1/2), 0⟩, strip362From0.certified 3 (by decide +kernel)⟩

def strip362Box0 : CountCover :=
  ⟨⟨⟨(181/420), (121/280)⟩, ⟨(-3182/3125), (10427/25000)⟩, (131/2500), (9607/10000), (32431/100000), (41333/100000), (2459/50000), (131/2500), (2878200491169/2800000000000), ⟨(4952094771/10000000000), (4988875039/10000000000)⟩, ⟨(-7937300187049/15625000000000), (52019000031653/250000000000000)⟩⟩,
   [⟨⟨(181/420), (121/280)⟩, [strip362Cell0, strip362Cell1, strip362Cell2]⟩]⟩

theorem strip362Box0_checked : strip362Box0.check 15 = true := by decide +kernel

def strip362Box1 : CountCover :=
  ⟨⟨⟨(181/420), (121/280)⟩, ⟨(41707/100000), (37277/50000)⟩, (1443/50000), (97789/100000), (30383/100000), (38667/100000), (2723/100000), (1443/50000), (2878200491169/2800000000000), ⟨(4952094771/10000000000), (4973121839/10000000000)⟩, ⟨(206537016614097/1000000000000000), (185383062792403/500000000000000)⟩⟩,
   [⟨⟨(181/420), (121/280)⟩, [strip362Cell3]⟩]⟩

theorem strip362Box1_checked : strip362Box1.check 15 = true := by decide +kernel

def strip362Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip362Box0, strip362Box0_checked⟩,
   ⟨strip362Box1, strip362Box1_checked⟩]

end Sharp.Step15.CountPlacement
