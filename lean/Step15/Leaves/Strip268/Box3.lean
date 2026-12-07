module

public import Step15.CountPlacement.Strip268

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip268

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input24 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (67/210), (269/840), (-1/2), (-601396507/1250000000), (4517524809/2500000000), (-531250000000000000000/3162267366058220600061), 2⟩],
   [⟨5, (67/210), (269/840), 0, (71341043/2000000000), (4517524809/2500000000), (429687500000000000000/3952834208421011474463), 2⟩],
   (698162500000/1653991225601)⟩

theorem checked24 : input24.check 15 strip268Cell24 strip268Box3.domain := by decide +kernel

def input25 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (67/210), (269/840), 0, (71341043/2000000000), (4517524809/2500000000), (429687500000000000000/3952834208421011474463), 2⟩],
   [⟨5, (67/210), (269/840), (1/4), (145233961/500000000), (4517524809/2500000000), (976562500000000000000/3952834208421011474463), 3⟩],
   (349081250000/381690282831)⟩

theorem checked25 : input25.check 15 strip268Cell25 strip268Box3.domain := by decide +kernel

def input26 : CountLeafInput :=
  ⟨(51/64),
   [0],
   [⟨5, (67/210), (269/840), (1/4), (145233961/500000000), (4517524809/2500000000), (976562500000000000000/3952834208421011474463), 3⟩],
   [⟨5, (67/210), (269/840), (1/2), (41931011/78125000), (4517524809/2500000000), (507812500000000000000/1317611402807003824821), 3⟩],
   (2219610425941084729/1653991225601000000)⟩

theorem checked26 : input26.check 15 strip268Cell26 strip268Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip268Box3.domain 15)
  | 24 => some ⟨strip268Cell24, input24.certify checked24⟩
  | 25 => some ⟨strip268Cell25, input25.certify checked25⟩
  | 26 => some ⟨strip268Cell26, input26.certify checked26⟩
  | _ => none

theorem covers3 : strip268Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip268
