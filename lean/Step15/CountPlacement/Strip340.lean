module

public import Step15.Cover.Strip340

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip340Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(17/42), (101450073319809/250000000000000)⟩, ⟨0, (1/4)⟩, strip340From0.certified 0 (by decide +kernel)⟩

def strip340Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(17/42), (341/840)⟩, ⟨(1/4), (1/2)⟩, strip340From0.certified 1 (by decide +kernel)⟩

def strip340Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(17/42), (341/840)⟩, ⟨(-1/2), 0⟩, strip340From0.certified 2 (by decide +kernel)⟩

def strip340Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(17/42), (341/840)⟩, ⟨0, (1/4)⟩, strip340From0.certified 3 (by decide +kernel)⟩

def strip340Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(17/42), (341/840)⟩, ⟨(1/4), (1/2)⟩, strip340From0.certified 4 (by decide +kernel)⟩

def strip340Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(17/42), (341/840)⟩, ⟨0, (1/2)⟩, strip340From0.certified 5 (by decide +kernel)⟩

def strip340Cell6 : CountRectangle :=
  ⟨6, 7, ⟨(24313320424601/60000000000000), (341/840)⟩, ⟨(-1/2), 0⟩, strip340From0.certified 6 (by decide +kernel)⟩

def strip340Box0 : CountCover :=
  ⟨⟨⟨(17/42), (341/840)⟩, ⟨(-16743/10000), (41541/100000)⟩, (13137/100000), (18137/20000), (43169/100000), (11601/20000), (13001/100000), (13137/100000), (4427624827181/4200000000000), ⟨(2454229539/5000000000), (2499565189/5000000000)⟩, ⟨(-41850219959427/50000000000000), (103834437516249/500000000000000)⟩⟩,
   [⟨⟨(17/42), (101450073319809/250000000000000)⟩, [strip340Cell0, strip340Cell1, strip340Cell2, strip340Cell3, strip340Cell4]⟩,
    ⟨⟨(101450073319809/250000000000000), (341/840)⟩, [strip340Cell1, strip340Cell2, strip340Cell3, strip340Cell4]⟩]⟩

theorem strip340Box0_checked : strip340Box0.check 15 = true := by decide +kernel

def strip340Box1 : CountCover :=
  ⟨⟨⟨(17/42), (341/840)⟩, ⟨(2077/5000), (85337/100000)⟩, (563/12500), (96523/100000), (6287/20000), (5531/12500), (561/12500), (563/12500), (4427624827181/4200000000000), ⟨(2454229539/5000000000), (19764927/40000000)⟩, ⟨(5097434752503/25000000000000), (1686679575399/4000000000000)⟩⟩,
   [⟨⟨(17/42), (24313320424601/60000000000000)⟩, [strip340Cell5]⟩,
    ⟨⟨(24313320424601/60000000000000), (341/840)⟩, [strip340Cell5, strip340Cell6]⟩]⟩

theorem strip340Box1_checked : strip340Box1.check 15 = true := by decide +kernel

def strip340Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip340Box0, strip340Box0_checked⟩,
   ⟨strip340Box1, strip340Box1_checked⟩]

end Sharp.Step15.CountPlacement
