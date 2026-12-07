module

public import Eighteen.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip245

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [1],
   [⟨5, (7/24), (41/140), (-3/4), (-3502134893/5000000000), (9653565483/5000000000), (-7150000000000000000000/13514991674896933945353), 3⟩],
   [⟨5, (7/24), (41/140), (-1/2), (-1183167909/2500000000), (9653565483/5000000000), (-200000000000000000000/500555247218404960939), 3⟩],
   (-1009639322688372394719475463915383857/770178115801538567500000000000000000)⟩

theorem checked0 : input0.check 18 strip245Cell0 strip245Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [1],
   [⟨5, (7/24), (41/140), (-1/2), (-1183167909/2500000000), (9653565483/5000000000), (-200000000000000000000/500555247218404960939), 3⟩],
   [⟨5, (7/24), (41/140), (-3/8), (-1774803771/5000000000), (9653565483/5000000000), (-4525000000000000000000/13514991674896933945353), 2⟩],
   (-2407600905300000000/2156498724244307989)⟩

theorem checked1 : input1.check 18 strip245Cell1 strip245Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (7/24), (41/140), (-3/8), (-1774803771/5000000000), (9653565483/5000000000), (-4525000000000000000000/13514991674896933945353), 2⟩],
   [⟨5, (7/24), (41/140), (-1/4), (-2340627589/10000000000), (9653565483/5000000000), (-3650000000000000000000/13514991674896933945353), 2⟩],
   (-1975970165940000000/2156498724244307989)⟩

theorem checked2 : input2.check 18 strip245Cell2 strip245Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (7/24), (41/140), (-1/4), (-2340627589/10000000000), (9653565483/5000000000), (-3650000000000000000000/13514991674896933945353), 2⟩],
   [⟨5, (7/24), (41/140), 0, (27244257/2000000000), (9653565483/5000000000), (-1900000000000000000000/13514991674896933945353), 2⟩],
   (-11922687583174353383127/18513897014460061718750)⟩

theorem checked3 : input3.check 18 strip245Cell3 strip245Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip245Box0.domain 18)
  | 0 => some ⟨strip245Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip245Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip245Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip245Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip245Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip245
