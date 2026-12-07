module

public import Step16.CountPlacement.Strip386

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip386

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨7, (193/420), (129/280), (-1/2), (-5023535117/10000000000), (4984542433/2500000000), (-476562500/1090368657), 3⟩],
   [⟨7, (193/420), (103/224), 0, 0, (9967661359/5000000000), (-6250000000/34886814753), 2⟩, ⟨7, (103/224), (773/1680), 0, 0, (4984069719/2500000000), (-9500000000/52332732039), 2⟩, ⟨7, (773/1680), (221/480), 0, 0, (19937227881/10000000000), (-275000000/1495292091), 2⟩, ⟨7, (221/480), (129/280), 0, 0, (4984542433/2500000000), (-203125000/1090368657), 2⟩],
   (-370047784087822724137653869984866666909/670880119375038898990156250000000000000)⟩

theorem checked0 : input0.check 16 strip386Cell0 strip386Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨7, (193/420), (103/224), 0, 0, (9967661359/5000000000), (-6250000000/34886814753), 2⟩, ⟨7, (103/224), (773/1680), 0, 0, (4984069719/2500000000), (-9500000000/52332732039), 2⟩, ⟨7, (773/1680), (221/480), 0, 0, (19937227881/10000000000), (-275000000/1495292091), 2⟩, ⟨7, (221/480), (129/280), 0, 0, (4984542433/2500000000), (-203125000/1090368657), 2⟩],
   [⟨7, (193/420), (129/280), (1/2), (497921553/1000000000), (4984542433/2500000000), (9000000000000000000000/139567188124034891797031), 2⟩],
   (1038865800000/4366721098367)⟩

theorem checked1 : input1.check 16 strip386Cell1 strip386Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨8, (193/420), (129/280), (-1/2), (-4794326193/10000000000), (4984542433/2500000000), (9000000000000000000000/139567188124034891797031), 2⟩],
   [⟨8, (193/420), (129/280), 0, (92921447/2000000000), (4984542433/2500000000), (44000000000000000000000/139567188124034891797031), 3⟩],
   (143794996968647166219/272920068647937500000)⟩

theorem checked2 : input2.check 16 strip386Cell2 strip386Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip386Box0.domain 16)
  | 0 => some ⟨strip386Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip386Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip386Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip386Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip386
