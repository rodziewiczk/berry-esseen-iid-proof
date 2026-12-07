module

public import Eighteen.Cover.Strip276

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip276Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(23/70), (5921967165265447/18000000000000000)⟩, ⟨0, (1/8)⟩, strip276From0.certified 0 (by decide +kernel)⟩

def strip276Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(23/70), (277/840)⟩, ⟨(1/8), (3/16)⟩, strip276From0.certified 1 (by decide +kernel)⟩

def strip276Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(23/70), (277/840)⟩, ⟨(3/16), (1/4)⟩, strip276From0.certified 2 (by decide +kernel)⟩

def strip276Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(23/70), (277/840)⟩, ⟨(1/4), (1/2)⟩, strip276From0.certified 3 (by decide +kernel)⟩

def strip276Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(23/70), (277/840)⟩, ⟨(-1/2), 0⟩, strip276From0.certified 4 (by decide +kernel)⟩

def strip276Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(23/70), (277/840)⟩, ⟨0, (1/4)⟩, strip276From0.certified 5 (by decide +kernel)⟩

def strip276Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(23/70), (277/840)⟩, ⟨(1/4), (1/2)⟩, strip276From0.certified 6 (by decide +kernel)⟩

def strip276Cell7 : CountRectangle :=
  ⟨7, 7, ⟨(23/70), (277/840)⟩, ⟨(-1/2), 0⟩, strip276From0.certified 7 (by decide +kernel)⟩

def strip276Box0 : CountCover :=
  ⟨⟨⟨(23/70), (277/840)⟩, ⟨(-166461/100000), (124573/100000)⟩, (2953/20000), (91931/100000), (39619/100000), (61877/100000), (2953/20000), (11277/100000), (664626827569/560000000000), ⟨(4696937777/10000000000), (4787711027/10000000000)⟩, ⟨(-796967165265447/1000000000000000), (596419525766471/1000000000000000)⟩⟩,
   [⟨⟨(23/70), (5921967165265447/18000000000000000)⟩, [strip276Cell0, strip276Cell1, strip276Cell2, strip276Cell3, strip276Cell4, strip276Cell5, strip276Cell6, strip276Cell7]⟩,
    ⟨⟨(5921967165265447/18000000000000000), (277/840)⟩, [strip276Cell1, strip276Cell2, strip276Cell3, strip276Cell4, strip276Cell5, strip276Cell6, strip276Cell7]⟩]⟩

theorem strip276Box0_checked : strip276Box0.check 18 = true := by decide +kernel

def strip276Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip276Box0, strip276Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
