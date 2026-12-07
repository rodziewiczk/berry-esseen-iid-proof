module

public import Step15.CountPlacement.Strip388

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip388

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (97/210), (389/840), (-1/2), (-2534323909/5000000000), (9656048077/5000000000), (-6250000000000000000000/27036934612055213299293), 2⟩],
   [⟨7, (97/210), (37/80), 0, 0, (19310376097/10000000000), (19531250000000000000/603449253050037854661), 2⟩, ⟨7, (37/80), (389/840), 0, 0, (9656048077/5000000000), (19531250000000000000/704086838996988825273), 2⟩],
   (418897500000/3643046484347)⟩

theorem checked0 : input0.check 15 strip388Cell0 strip388Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (97/210), (37/80), 0, 0, (19310376097/10000000000), (19531250000000000000/603449253050037854661), 2⟩, ⟨7, (37/80), (389/840), 0, 0, (9656048077/5000000000), (19531250000000000000/704086838996988825273), 2⟩],
   [⟨7, (97/210), (389/840), (1/2), (4994494821/10000000000), (9656048077/5000000000), (605468750000000000000/2112260516990966475819), 3⟩],
   (3849228994578883461/7286092968694000000)⟩

theorem checked1 : input1.check 15 strip388Cell1 strip388Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip388Box0.domain 15)
  | 0 => some ⟨strip388Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip388Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip388Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip388
