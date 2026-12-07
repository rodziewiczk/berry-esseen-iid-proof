module

public import Seventeen.CountPlacement.Strip408

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip408

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨8, (17/35), (409/840), (-1/2), (-1256136431/2500000000), (20608456397/10000000000), (-163250000000000000000000/432777584312651337465321), 3⟩],
   [⟨8, (17/35), (817/1680), 0, 0, (10303899389/5000000000), (-56125000000000000000000/432763774316699205875649), 2⟩, ⟨8, (817/1680), (409/840), 0, 0, (20608456397/10000000000), (-58250000000000000000000/432777584312651337465321), 2⟩],
   (-1295355281372980644540769989548204691/3185128346201130990100000000000000000)⟩

theorem checked0 : input0.check 17 strip408Cell0 strip408Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨8, (17/35), (817/1680), 0, 0, (10303899389/5000000000), (-56125000000000000000000/432763774316699205875649), 2⟩, ⟨8, (817/1680), (409/840), 0, 0, (20608456397/10000000000), (-58250000000000000000000/432777584312651337465321), 2⟩],
   [⟨8, (17/35), (409/840), (1/2), (5007006971/10000000000), (20608456397/10000000000), (11687500000000000000000/108194396099835379896303), 2⟩],
   (17454062500/44981628903)⟩

theorem checked1 : input1.check 17 strip408Cell1 strip408Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨9, (17/35), (409/840), (-1/2), (-4698463207/10000000000), (20608456397/10000000000), (11687500000000000000000/108194396099835379896303), 2⟩],
   [⟨9, (17/35), (409/840), 0, (554411219/10000000000), (20608456397/10000000000), (37937500000000000000000/108194396099835379896303), 3⟩],
   (101349556239998806411/244700061232320000000)⟩

theorem checked2 : input2.check 17 strip408Cell2 strip408Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip408Box0.domain 17)
  | 0 => some ⟨strip408Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip408Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip408Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip408Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip408
