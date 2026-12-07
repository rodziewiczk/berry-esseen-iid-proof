module

public import Step16.CountPlacement.Strip242

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip242

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input26 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (121/420), (81/280), (-1/4), (-1876667111/10000000000), (9068615987/5000000000), (4250000000000000000000/63480311916015870077979), 2⟩],
   [⟨5, (121/420), (81/280), 0, (379991521/5000000000), (9068615987/5000000000), (13000000000000000000000/63480311916015870077979), 2⟩],
   (137398380000000/163845888396047)⟩

theorem checked26 : input26.check 16 strip242Cell26 strip242Box4.domain := by decide +kernel

def input27 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (121/420), (81/280), 0, (379991521/5000000000), (9068615987/5000000000), (13000000000000000000000/63480311916015870077979), 2⟩],
   [⟨5, (121/420), (81/280), (1/2), (5760812937/10000000000), (9068615987/5000000000), (30500000000000000000000/63480311916015870077979), 4⟩],
   (38419238427156634257/25600920061882343750)⟩

theorem checked27 : input27.check 16 strip242Cell27 strip242Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip242Box4.domain 16)
  | 26 => some ⟨strip242Cell26, input26.certify checked26⟩
  | 27 => some ⟨strip242Cell27, input27.certify checked27⟩
  | _ => none

theorem covers4 : strip242Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step16.Leaves.Strip242
