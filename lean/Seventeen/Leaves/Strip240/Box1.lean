module

public import Seventeen.CountPlacement.Strip240

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip240

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨5, (2/7), (241/840), (-1/2), (-4700795583/10000000000), (745979853/400000000), (-79250000000000000000000/391639422755957429894379), 2⟩],
   [⟨5, (2/7), (241/840), (-1/4), (-430542729/2000000000), (745979853/400000000), (-26750000000000000000000/391639422755957429894379), 2⟩],
   (-503376139160885014658604449451332073/2415829527005349558400000000000000000)⟩

theorem checked5 : input5.check 17 strip240Cell5 strip240Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (2/7), (241/840), (-1/4), (-430542729/2000000000), (745979853/400000000), (-26750000000000000000000/391639422755957429894379), 2⟩],
   [⟨5, (2/7), (241/840), 0, (83689387/2000000000), (745979853/400000000), (804687500000000000000/12238731963832426079517), 2⟩],
   (6912500/22364057)⟩

theorem checked6 : input6.check 17 strip240Cell6 strip240Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (2/7), (241/840), 0, (83689387/2000000000), (745979853/400000000), (804687500000000000000/12238731963832426079517), 2⟩],
   [⟨5, (2/7), (241/840), (1/4), (296542937/1000000000), (745979853/400000000), (2445312500000000000000/12238731963832426079517), 2⟩],
   (314615352780785497/894562280000000000)⟩

theorem checked7 : input7.check 17 strip240Cell7 strip240Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip240Box1.domain 17)
  | 5 => some ⟨strip240Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip240Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip240Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip240Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip240
