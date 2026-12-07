module

public import Step16.CountPlacement.Strip287

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip287

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input15 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨6, (41/120), (12/35), (-1/2), (-587972567/1250000000), (1898656883/1000000000), (31250000000000000000/4153311932001038327983), 2⟩],
   [⟨6, (41/120), (12/35), 0, (620469719/10000000000), (1898656883/1000000000), (1125000000000000000000/4153311932001038327983), 3⟩],
   (60470922646899243/60765644195312500)⟩

theorem checked15 : input15.check 16 strip287Cell15 strip287Box2.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨6, (683475332621673/2000000000000000), (12/35), 0, (631226127/10000000000), (1898656883/1000000000), (1125000000000000000000/4153311932001038327983), 3⟩],
   [⟨6, (683475332621673/2000000000000000), (12/35), (1/2), (2789418473/5000000000), (1898656883/1000000000), (2218750000000000000000/4153311932001038327983), 4⟩],
   (353866880674447422000000000000000000000/355644852266024602653452017340468174593)⟩

theorem checked16 : input16.check 16 strip287Cell16 strip287Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip287Box2.domain 16)
  | 15 => some ⟨strip287Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip287Cell16, input16.certify checked16⟩
  | _ => none

theorem covers2 : strip287Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip287
