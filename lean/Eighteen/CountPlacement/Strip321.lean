module

public import Eighteen.Cover.Strip321

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip321Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(107/280), (23/60)⟩, ⟨0, (1/2)⟩, strip321From0.certified 0 (by decide +kernel)⟩

def strip321Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(107/280), (23/60)⟩, ⟨(-1/2), 0⟩, strip321From0.certified 1 (by decide +kernel)⟩

def strip321Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(107/280), (23/60)⟩, ⟨0, (1/2)⟩, strip321From0.certified 2 (by decide +kernel)⟩

def strip321Box0 : CountCover :=
  ⟨⟨⟨(107/280), (23/60)⟩, ⟨(-32043/25000), (967/1000)⟩, (1701/20000), (23689/25000), (33231/100000), (3067/6250), (1701/20000), (3983/50000), (650626020487/600000000000), ⟨(971822399/2000000000), (2455167453/5000000000)⟩, ⟨(-78670930696479/125000000000000), (2374146927051/5000000000000)⟩⟩,
   [⟨⟨(107/280), (23/60)⟩, [strip321Cell0, strip321Cell1, strip321Cell2]⟩]⟩

theorem strip321Box0_checked : strip321Box0.check 18 = true := by decide +kernel

def strip321Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip321Box0, strip321Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
