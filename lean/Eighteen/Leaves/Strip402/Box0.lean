module

public import Eighteen.CountPlacement.Strip402

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip402

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨8, (67/140), (23/48), 0, 0, (10597390599/5000000000), (-1562500000000000000000/5298695298484614153621), 2⟩, ⟨8, (23/48), (403/840), 0, 0, (5298954821/2500000000), (-11125000000000000000000/37092683745708116559957), 2⟩],
   [⟨8, (67/140), (403/840), (1/2), (5104162499/10000000000), (5298954821/2500000000), (-2375000000000000000000/37092683745708116559957), 2⟩],
   (-15206434044972648749680119317345772411/84231738907416579652656250000000000000)⟩

theorem checked0 : input0.check 18 strip402Cell0 strip402Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨9, (67/140), (403/840), (-1/2), (-499487349/1000000000), (5298954821/2500000000), (-2375000000000000000000/37092683745708116559957), 2⟩],
   [⟨9, (67/140), (403/840), 0, (36048613/2500000000), (5298954821/2500000000), (106250000000000000000/618211395885691343197), 2⟩],
   (5084534117889401/11626787380000000)⟩

theorem checked1 : input1.check 18 strip402Cell1 strip402Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip402Box0.domain 18)
  | 0 => some ⟨strip402Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip402Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip402Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip402
