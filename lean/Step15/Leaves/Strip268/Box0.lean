module

public import Step15.CountPlacement.Strip268

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip268

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (67/210), (269/840), 0, (52329527/2000000000), (4517524809/2500000000), (-156250000000000000000/351363040673135622229), 3⟩],
   [⟨4, (67/210), (269/840), (1/8), (1490293617/10000000000), (4517524809/2500000000), (-1187500000000000000000/3162267366058220600061), 3⟩],
   (-158021093644701624939314565149457468861/144046594450445836345625000000000000000)⟩

theorem checked0 : input0.check 15 strip268Cell0 strip268Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (67/210), (179/560), (1/8), (1583823363/10000000000), (18061200169/10000000000), (-46875000000000000000000/126428401179271145955119), 3⟩],
   [⟨4, (67/210), (179/560), (3/16), (442392673/2000000000), (18061200169/10000000000), (-42500000000000000000000/126428401179271145955119), 2⟩],
   (-1245744848414062500/1221360143768088467)⟩

theorem checked1 : input1.check 15 strip268Cell1 strip268Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (179/560), (269/840), (1/8), (1589822101/10000000000), (4517524809/2500000000), (-1187500000000000000000/3162267366058220600061), 3⟩],
   [⟨4, (179/560), (269/840), (3/16), (1108973251/5000000000), (4517524809/2500000000), (-359375000000000000000/1054089122019406866687), 3⟩],
   (-564217924751250000000/546850847576158680329)⟩

theorem checked2 : input2.check 15 strip268Cell2 strip268Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (67/210), (269/840), (-13/16), (-3973067757/5000000000), (4517524809/2500000000), (-359375000000000000000/1054089122019406866687), 3⟩],
   [⟨5, (67/210), (269/840), (-3/4), (-1466173259/2000000000), (4517524809/2500000000), (-968750000000000000000/3162267366058220600061), 2⟩],
   (-212605135537060546875/230474551120713338153)⟩

theorem checked3 : input3.check 15 strip268Cell3 strip268Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (67/210), (269/840), (-3/4), (-1466173259/2000000000), (4517524809/2500000000), (-968750000000000000000/3162267366058220600061), 2⟩],
   [⟨5, (67/210), (269/840), (-1/2), (-601396507/1250000000), (4517524809/2500000000), (-531250000000000000000/3162267366058220600061), 2⟩],
   (-71273155888109351576718423/113464394397889643398400000)⟩

theorem checked4 : input4.check 15 strip268Cell4 strip268Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip268Box0.domain 15)
  | 0 => some ⟨strip268Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip268Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip268Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip268Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip268Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip268Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip268
