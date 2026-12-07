module

public import Seventeen.CountPlacement.Strip398

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip398

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨8, (199/420), (19/40), (-1/2), (-5083452939/10000000000), (40214341/19531250), (-718750000000000000000/2573717823541960792037), 2⟩],
   [⟨8, (199/420), (797/1680), 0, 0, (5147124819/2500000000), (-681250000000000000000/21617924237784517420239), 2⟩, ⟨8, (797/1680), (19/40), 0, 0, (40214341/19531250), (-93750000000000000000/2573717823541960792037), 2⟩],
   (-141103261246594947472902929684078466697/1635951068739651303753750000000000000000)⟩

theorem checked0 : input0.check 17 strip398Cell0 strip398Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨8, (199/420), (797/1680), 0, 0, (5147124819/2500000000), (-681250000000000000000/21617924237784517420239), 2⟩, ⟨8, (797/1680), (19/40), 0, 0, (40214341/19531250), (-93750000000000000000/2573717823541960792037), 2⟩],
   [⟨8, (199/420), (19/40), (1/2), (4960182141/10000000000), (40214341/19531250), (2125000000000000000000/10294871296231892854001), 2⟩],
   (202857634524922036443/439186245469166000000)⟩

theorem checked1 : input1.check 17 strip398Cell1 strip398Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip398Box0.domain 17)
  | 0 => some ⟨strip398Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip398Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip398Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip398
