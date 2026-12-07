module

public import Step16.CountPlacement.Strip224

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip224

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(57/64),
   [1],
   [⟨4, (4/15), (15/56), (-3/4), (-6737343633/10000000000), (17713709669/10000000000), (-18125000000/30998991919), 3⟩],
   [⟨4, (4/15), (15/56), (-1/2), (-4518928623/10000000000), (17713709669/10000000000), (-13750000000/30998991919), 3⟩],
   (-237347304789712215919340450686834337/163634130310283985000000000000000000)⟩

theorem checked0 : input0.check 16 strip224Cell0 strip224Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (4/15), (15/56), (-1/2), (-4518928623/10000000000), (17713709669/10000000000), (-13750000000/30998991919), 3⟩],
   [⟨4, (4/15), (15/56), 0, (306329839/10000000000), (17713709669/10000000000), (-5000000000/30998991919), 2⟩],
   (-26868857025695744173709/39668880075220360000000)⟩

theorem checked1 : input1.check 16 strip224Cell1 strip224Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip224Box0.domain 16)
  | 0 => some ⟨strip224Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip224Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip224Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip224
