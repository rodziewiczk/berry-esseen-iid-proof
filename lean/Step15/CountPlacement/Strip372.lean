module

public import Step15.Cover.Strip372

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip372Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(31/70), (373/840)⟩, ⟨0, (1/2)⟩, strip372From0.certified 0 (by decide +kernel)⟩

def strip372Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(31/70), (373/840)⟩, ⟨(-1/2), 0⟩, strip372From0.certified 1 (by decide +kernel)⟩

def strip372Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(31/70), (373/840)⟩, ⟨(-1/2), 0⟩, strip372From0.certified 2 (by decide +kernel)⟩

def strip372Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(2216225409135087/5000000000000000), (373/840)⟩, ⟨0, (1/2)⟩, strip372From0.certified 3 (by decide +kernel)⟩

def strip372Box0 : CountCover :=
  ⟨⟨⟨(31/70), (373/840)⟩, ⟨(-92441/100000), (8481/20000)⟩, (2071/50000), (48441/50000), (15853/50000), (38293/100000), (3813/100000), (2071/50000), (76419194507/75000000000), ⟨(2483619807/5000000000), (4996305279/10000000000)⟩, ⟨(-461863456296039/1000000000000000), (42373665071199/200000000000000)⟩⟩,
   [⟨⟨(31/70), (373/840)⟩, [strip372Cell0, strip372Cell1]⟩]⟩

theorem strip372Box0_checked : strip372Box0.check 15 = true := by decide +kernel

def strip372Box1 : CountCover :=
  ⟨⟨⟨(31/70), (373/840)⟩, ⟨(10601/25000), (70501/100000)⟩, (2187/100000), (24587/25000), (15141/50000), (3629/10000), (1009/50000), (2187/100000), (76419194507/75000000000), ⟨(2483619807/5000000000), (4983245239/10000000000)⟩, ⟨(26328853574007/125000000000000), (351323772594739/1000000000000000)⟩⟩,
   [⟨⟨(31/70), (2216225409135087/5000000000000000)⟩, [strip372Cell2]⟩,
    ⟨⟨(2216225409135087/5000000000000000), (373/840)⟩, [strip372Cell2, strip372Cell3]⟩]⟩

theorem strip372Box1_checked : strip372Box1.check 15 = true := by decide +kernel

def strip372Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip372Box0, strip372Box0_checked⟩,
   ⟨strip372Box1, strip372Box1_checked⟩]

end Sharp.Step15.CountPlacement
