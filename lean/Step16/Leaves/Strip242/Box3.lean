module

public import Step16.CountPlacement.Strip242

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip242

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input22 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (121/420), (288343548631249/1000000000000000), (-25/32), (-7333879529/10000000000), (18119670929/10000000000), (-24671673631249/113247943300000), 2⟩],
   [⟨5, (121/420), (288343548631249/1000000000000000), (-3/4), (-7007671659/10000000000), (18119670929/10000000000), (-22718548631249/113247943300000), 2⟩],
   (-2917409915472588463881505162656665296000000/4225723260020133777991781672121590725100821)⟩

theorem checked22 : input22.check 16 strip242Cell22 strip242Box3.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (121/420), (81/280), (-3/4), (-897039933/1250000000), (9068615987/5000000000), (-125000000/598870867), 2⟩],
   [⟨5, (121/420), (81/280), (-1/2), (-141856829/312500000), (9068615987/5000000000), (-2250000000/31740155951), 2⟩],
   (-515618391517713275694289198863574537/2458324467995834674843750000000000000)⟩

theorem checked23 : input23.check 16 strip242Cell23 strip242Box3.domain := by decide +kernel

def input24 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (121/420), (81/280), (-1/2), (-141856829/312500000), (9068615987/5000000000), (-2250000000/31740155951), 2⟩],
   [⟨5, (121/420), (81/280), (-1/4), (-1876667111/10000000000), (9068615987/5000000000), (4250000000000000000000/63480311916015870077979), 2⟩],
   (49429905000000/163845888396047)⟩

theorem checked24 : input24.check 16 strip242Cell24 strip242Box3.domain := by decide +kernel

def input25 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (121/420), (81/280), (-1/4), (-1876667111/10000000000), (9068615987/5000000000), (4250000000000000000000/63480311916015870077979), 2⟩],
   [⟨5, (121/420), (81/280), 0, (379991521/5000000000), (9068615987/5000000000), (13000000000000000000000/63480311916015870077979), 2⟩],
   (36758595058427923443/102403680247529375000)⟩

theorem checked25 : input25.check 16 strip242Cell25 strip242Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip242Box3.domain 16)
  | 22 => some ⟨strip242Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip242Cell23, input23.certify checked23⟩
  | 24 => some ⟨strip242Cell24, input24.certify checked24⟩
  | 25 => some ⟨strip242Cell25, input25.certify checked25⟩
  | _ => none

theorem covers3 : strip242Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip242
