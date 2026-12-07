module

public import Eighteen.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip245

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (7/24), (41/140), (-1/2), (-1183167909/2500000000), (9653565483/5000000000), (-200000000000000000000/500555247218404960939), 3⟩],
   [⟨5, (7/24), (41/140), 0, (27244257/2000000000), (9653565483/5000000000), (-1900000000000000000000/13514991674896933945353), 2⟩],
   (-9190540628527263924386917560047252211/18845542737920630787500000000000000000)⟩

theorem checked4 : input4.check 18 strip245Cell4 strip245Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (7/24), (41/140), 0, (27244257/2000000000), (9653565483/5000000000), (-1900000000000000000000/13514991674896933945353), 2⟩],
   [⟨5, (7/24), (41/140), (1/8), (1392486341/10000000000), (9653565483/5000000000), (-1025000000000000000000/13514991674896933945353), 2⟩],
   (-2591073411300000000/10553503933235553241)⟩

theorem checked5 : input5.check 18 strip245Cell5 strip245Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (7/24), (41/140), (1/8), (1392486341/10000000000), (9653565483/5000000000), (-1025000000000000000000/13514991674896933945353), 2⟩],
   [⟨5, (7/24), (41/140), (3/16), (40465311/200000000), (9653565483/5000000000), (-587500000000000000000/13514991674896933945353), 2⟩],
   (-1304726039212500000/10553503933235553241)⟩

theorem checked6 : input6.check 18 strip245Cell6 strip245Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (7/24), (41/140), (3/16), (40465311/200000000), (9653565483/5000000000), (-587500000000000000000/13514991674896933945353), 2⟩],
   [⟨5, (7/24), (41/140), (1/4), (2654932937/10000000000), (9653565483/5000000000), (-50000000000000000000/4504997224965644648451), 2⟩],
   0⟩

theorem checked7 : input7.check 18 strip245Cell7 strip245Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(29/32),
   [0],
   [⟨5, (7/24), (41/140), (1/4), (2654932937/10000000000), (9653565483/5000000000), (-50000000000000000000/4504997224965644648451), 2⟩],
   [⟨5, (7/24), (41/140), (1/2), (5177261859/10000000000), (9653565483/5000000000), (200000000000000000000/1689373959733745992553), 2⟩],
   (2711152160434529883/8451411077593750000)⟩

theorem checked8 : input8.check 18 strip245Cell8 strip245Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip245Box1.domain 18)
  | 4 => some ⟨strip245Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip245Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip245Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip245Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip245Cell8, input8.certify checked8⟩
  | _ => none

theorem covers1 : strip245Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip245
