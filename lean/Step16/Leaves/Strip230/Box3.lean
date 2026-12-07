module

public import Step16.CountPlacement.Strip230

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip230

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input24 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨5, (23/84), (11/40), (-1/2), (-4145611353/10000000000), (178605711/100000000), (40000000000000000000/714422844000178605711), 2⟩],
   [⟨5, (23/84), (11/40), (-1/4), (-85337261/625000000), (178605711/100000000), (140000000000000000000/714422844000178605711), 3⟩],
   (1298582250/1564037743)⟩

theorem checked24 : input24.check 16 strip230Cell24 strip230Box3.domain := by decide +kernel

def input25 : CountLeafInput :=
  ⟨(45/64),
   [],
   [⟨5, (23/84), (11/40), (-1/4), (-85337261/625000000), (178605711/100000000), (140000000000000000000/714422844000178605711), 3⟩],
   [⟨5, (23/84), (11/40), 0, (166855377/1250000000), (178605711/100000000), (80000000000000000000/238140948000059535237), 3⟩],
   (2178267000/1564037743)⟩

theorem checked25 : input25.check 16 strip230Cell25 strip230Box3.domain := by decide +kernel

def input26 : CountLeafInput :=
  ⟨(45/64),
   [],
   [⟨5, (23/84), (11/40), 0, (166855377/1250000000), (178605711/100000000), (80000000000000000000/238140948000059535237), 3⟩],
   [⟨5, (23/84), (11/40), (1/2), (315635393/500000000), (178605711/100000000), (440000000000000000000/714422844000178605711), 4⟩],
   (606738234636737118279/391009435750000000000)⟩

theorem checked26 : input26.check 16 strip230Cell26 strip230Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip230Box3.domain 16)
  | 24 => some ⟨strip230Cell24, input24.certify checked24⟩
  | 25 => some ⟨strip230Cell25, input25.certify checked25⟩
  | 26 => some ⟨strip230Cell26, input26.certify checked26⟩
  | _ => none

theorem covers3 : strip230Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip230
