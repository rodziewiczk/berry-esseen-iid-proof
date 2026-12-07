module

public import Step15.CountPlacement.Strip381

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip381

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨6, (127/280), (191/420), 0, (30999591/5000000000), (9642746913/5000000000), (-28750000000000000000000/67499228389651686580603), 3⟩],
   [⟨6, (127/280), (191/420), (1/2), (5278724233/10000000000), (9642746913/5000000000), (-11250000000000000000000/67499228389651686580603), 2⟩],
   (-1027733701004197302675113702963717553/2198127762149544678500000000000000000)⟩

theorem checked0 : input0.check 15 strip381Cell0 strip381Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (127/280), (191/420), (-1/2), (-5053793829/10000000000), (9642746913/5000000000), (-11250000000000000000000/67499228389651686580603), 2⟩],
   [⟨7, (127/280), (191/420), 0, (48891683/10000000000), (9642746913/5000000000), (78125000000000000000/843740355040306956477), 2⟩],
   (30719150000000/96735236168079)⟩

theorem checked1 : input1.check 15 strip381Cell1 strip381Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (127/280), (191/420), 0, (48891683/10000000000), (9642746913/5000000000), (78125000000000000000/843740355040306956477), 2⟩],
   [⟨7, (127/280), (191/420), (1/2), (2513383867/5000000000), (9642746913/5000000000), (296875000000000000000/843740355040306956477), 3⟩],
   (4838055249807051692/7557440325631171875)⟩

theorem checked2 : input2.check 15 strip381Cell2 strip381Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip381Box0.domain 15)
  | 0 => some ⟨strip381Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip381Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip381Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip381Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip381
