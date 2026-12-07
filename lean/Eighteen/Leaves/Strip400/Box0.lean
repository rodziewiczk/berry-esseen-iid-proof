module

public import Eighteen.CountPlacement.Strip400

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip400

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨8, (10/21), (267/560), 0, 0, (21190327381/10000000000), (-20375000000000000000000/74166145830188219336823), 2⟩, ⟨8, (267/560), (401/840), 0, 0, (4238297213/2000000000), (-20750000000000000000000/74170201217685971652639), 2⟩],
   [⟨8, (10/21), (401/840), (1/2), (1267967981/2500000000), (4238297213/2000000000), (-3250000000000000000000/74170201217685971652639), 2⟩],
   (-34177169959860492757932768094384689651/303112799345843377000000000000000000000)⟩

theorem checked0 : input0.check 18 strip400Cell0 strip400Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨9, (10/21), (401/840), (-1/2), (-995769359/2000000000), (4238297213/2000000000), (-3250000000000000000000/74170201217685971652639), 2⟩],
   [⟨9, (10/21), (401/840), 0, (43634369/2500000000), (4238297213/2000000000), (118750000000000000000/618085010271272467847), 3⟩],
   (490744608351345390987/1098752126560000000000)⟩

theorem checked1 : input1.check 18 strip400Cell1 strip400Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip400Box0.domain 18)
  | 0 => some ⟨strip400Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip400Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip400Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip400
