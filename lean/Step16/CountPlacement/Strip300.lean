module

public import Step16.Cover.Strip300

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip300Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(5/14), (43/120)⟩, ⟨(-1/2), 0⟩, strip300From0.certified 0 (by decide +kernel)⟩

def strip300Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(5/14), (43/120)⟩, ⟨0, (1/4)⟩, strip300From0.certified 1 (by decide +kernel)⟩

def strip300Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(5/14), (43/120)⟩, ⟨(1/4), (1/2)⟩, strip300From0.certified 2 (by decide +kernel)⟩

def strip300Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(5/14), (43/120)⟩, ⟨(-3/4), (-1/2)⟩, strip300From0.certified 3 (by decide +kernel)⟩

def strip300Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(5/14), (43/120)⟩, ⟨(-1/2), 0⟩, strip300From0.certified 4 (by decide +kernel)⟩

def strip300Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(5/14), (43/120)⟩, ⟨(-1/2), 0⟩, strip300From0.certified 5 (by decide +kernel)⟩

def strip300Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(5/14), (43/120)⟩, ⟨0, (1/2)⟩, strip300From0.certified 6 (by decide +kernel)⟩

def strip300Box0 : CountCover :=
  ⟨⟨⟨(5/14), (43/120)⟩, ⟨(-157563/100000), (-75421/100000)⟩, (6031/50000), (92257/100000), (19379/50000), (3631/6250), (6031/50000), (2567/25000), (675862503599/600000000000), ⟨(4791574237/10000000000), (1218270561/2500000000)⟩, ⟨(-191954364402843/250000000000000), (-361385320528777/1000000000000000)⟩⟩,
   [⟨⟨(5/14), (43/120)⟩, [strip300Cell0, strip300Cell1, strip300Cell2]⟩]⟩

theorem strip300Box0_checked : strip300Box0.check 16 = true := by decide +kernel

def strip300Box1 : CountCover :=
  ⟨⟨⟨(5/14), (43/120)⟩, ⟨(-37711/50000), (37339/100000)⟩, (14777/100000), (90453/100000), (20071/50000), (30031/50000), (14777/100000), (12547/100000), (675862503599/600000000000), ⟨(4791574237/10000000000), (1222615487/2500000000)⟩, ⟨(-46106052630257/125000000000000), (45651239669093/250000000000000)⟩⟩,
   [⟨⟨(5/14), (43/120)⟩, [strip300Cell3, strip300Cell4]⟩]⟩

theorem strip300Box1_checked : strip300Box1.check 16 = true := by decide +kernel

def strip300Box2 : CountCover :=
  ⟨⟨⟨(5/14), (43/120)⟩, ⟨(18669/50000), (103559/100000)⟩, (997/12500), (47357/50000), (8471/25000), (53163/100000), (997/12500), (6901/100000), (675862503599/600000000000), ⟨(4791574237/10000000000), (2423404401/5000000000)⟩, ⟨(89453899430553/500000000000000), (250965336363159/500000000000000)⟩⟩,
   [⟨⟨(5/14), (43/120)⟩, [strip300Cell5, strip300Cell6]⟩]⟩

theorem strip300Box2_checked : strip300Box2.check 16 = true := by decide +kernel

def strip300Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip300Box0, strip300Box0_checked⟩,
   ⟨strip300Box1, strip300Box1_checked⟩,
   ⟨strip300Box2, strip300Box2_checked⟩]

end Sharp.Step16.CountPlacement
