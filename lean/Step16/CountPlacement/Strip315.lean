module

public import Step16.Cover.Strip315

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip315Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(3/8), (79/210)⟩, ⟨0, (1/2)⟩, strip315From0.certified 0 (by decide +kernel)⟩

def strip315Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(3/8), (79/210)⟩, ⟨(-1/2), 0⟩, strip315From0.certified 1 (by decide +kernel)⟩

def strip315Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(3/8), (79/210)⟩, ⟨0, (1/2)⟩, strip315From0.certified 2 (by decide +kernel)⟩

def strip315Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(3/8), (79/210)⟩, ⟨0, (1/2)⟩, strip315From0.certified 3 (by decide +kernel)⟩

def strip315Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(1503965746610747/4000000000000000), (79/210)⟩, ⟨(-1/2), 0⟩, strip315From0.certified 4 (by decide +kernel)⟩

def strip315Box0 : CountCover :=
  ⟨⟨⟨(3/8), (79/210)⟩, ⟨(-72153/50000), (7523/20000)⟩, (2761/25000), (23147/25000), (36881/100000), (1679/3125), (2761/25000), (9999/100000), (2300402238439/2100000000000), ⟨(2420614591/5000000000), (491501477/1000000000)⟩, ⟨(-35463306069981/50000000000000), (3697565611471/20000000000000)⟩⟩,
   [⟨⟨(3/8), (79/210)⟩, [strip315Cell0, strip315Cell1, strip315Cell2]⟩]⟩

theorem strip315Box0_checked : strip315Box0.check 16 = true := by decide +kernel

def strip315Box1 : CountCover :=
  ⟨⟨⟨(3/8), (79/210)⟩, ⟨(18807/50000), (49503/50000)⟩, (1779/25000), (95199/100000), (16711/50000), (12593/25000), (1779/25000), (651/10000), (2300402238439/2100000000000), ⟨(2420614591/5000000000), (2444988251/5000000000)⟩, ⟨(45524498612937/250000000000000), (121034253389253/250000000000000)⟩⟩,
   [⟨⟨(3/8), (1503965746610747/4000000000000000)⟩, [strip315Cell3]⟩,
    ⟨⟨(1503965746610747/4000000000000000), (79/210)⟩, [strip315Cell3, strip315Cell4]⟩]⟩

theorem strip315Box1_checked : strip315Box1.check 16 = true := by decide +kernel

def strip315Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip315Box0, strip315Box0_checked⟩,
   ⟨strip315Box1, strip315Box1_checked⟩]

end Sharp.Step16.CountPlacement
