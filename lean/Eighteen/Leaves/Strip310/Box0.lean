module

public import Eighteen.CountPlacement.Strip310

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip310

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨6, (31/84), (311/840), (-1/2), (-480288529/1000000000), (20486369287/10000000000), (-20375000000000000000000/35851146250442128931871), 3⟩],
   [⟨6, (31/84), (207/560), 0, 0, (10239783049/5000000000), (-15250000000000000000000/47785654226505619548831), 2⟩, ⟨6, (207/560), (311/840), 0, 0, (20486369287/10000000000), (-3875000000000000000000/11950382083480709643957), 2⟩],
   (-162905344395049794423228238677803272713/156365711211756725975000000000000000000)⟩

theorem checked0 : input0.check 18 strip310Cell0 strip310Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨6, (31/84), (207/560), 0, 0, (10239783049/5000000000), (-15250000000000000000000/47785654226505619548831), 2⟩, ⟨6, (207/560), (311/840), 0, 0, (20486369287/10000000000), (-3875000000000000000000/11950382083480709643957), 2⟩],
   [⟨6, (31/84), (311/840), (1/2), (1004510723/2000000000), (20486369287/10000000000), (-2875000000000000000000/35851146250442128931871), 2⟩],
   (-46738480600000000/201762208015169969)⟩

theorem checked1 : input1.check 18 strip310Cell1 strip310Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (31/84), (311/840), (-1/2), (-4990947873/10000000000), (20486369287/10000000000), (-2875000000000000000000/35851146250442128931871), 2⟩],
   [⟨7, (31/84), (311/840), 0, (96361047/5000000000), (20486369287/10000000000), (293750000000000000000/1792557312893760016527), 2⟩],
   (2513385000000/3964122469687)⟩

theorem checked2 : input2.check 18 strip310Cell2 strip310Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (31/84), (311/840), 0, (96361047/5000000000), (20486369287/10000000000), (293750000000000000000/1792557312893760016527), 2⟩],
   [⟨7, (31/84), (311/840), (1/2), (1291416409/2500000000), (20486369287/10000000000), (243750000000000000000/597519104297920005509), 3⟩],
   (352459236812880586599/396412246968700000000)⟩

theorem checked3 : input3.check 18 strip310Cell3 strip310Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip310Box0.domain 18)
  | 0 => some ⟨strip310Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip310Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip310Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip310Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip310Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip310
