module

public import Step15.CountPlacement.Strip385

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip385

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨6, (11/24), (193/420), 0, (26359501/2000000000), (19301360497/10000000000), (-1250000000000000000000/2702190469072673767853), 3⟩],
   [⟨6, (11/24), (193/420), (1/2), (5368325909/10000000000), (19301360497/10000000000), (-550000000000000000000/2702190469072673767853), 2⟩],
   (-360523778826934137873794746208219757/616597444033187684031250000000000000)⟩

theorem checked0 : input0.check 15 strip385Cell0 strip385Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (11/24), (193/420), (-1/2), (-1013095641/2000000000), (19301360497/10000000000), (-550000000000000000000/2702190469072673767853), 2⟩],
   [⟨7, (11/24), (193/420), 0, (87529/125000000), (19301360497/10000000000), (78125000000000000000/1407390869591452676511), 2⟩],
   (71811000000/356256517903)⟩

theorem checked1 : input1.check 15 strip385Cell1 strip385Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (11/24), (193/420), 0, (87529/125000000), (19301360497/10000000000), (78125000000000000000/1407390869591452676511), 2⟩],
   [⟨7, (11/24), (193/420), (1/2), (5004685923/10000000000), (19301360497/10000000000), (1328125000000000000000/4222172608774358029533), 3⟩],
   (931585916796244983/1712771720687500000)⟩

theorem checked2 : input2.check 15 strip385Cell2 strip385Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip385Box0.domain 15)
  | 0 => some ⟨strip385Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip385Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip385Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip385Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip385
