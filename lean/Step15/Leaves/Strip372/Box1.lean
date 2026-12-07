module

public import Step15.CountPlacement.Strip372

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip372

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(13/16),
   [(3/2)],
   [⟨7, (31/70), (373/840), (-1/2), (-4994951821/10000000000), (3848656891/2000000000), (-3750000000000000000000/44900997058319924024923), 2⟩],
   [⟨7, (31/70), (373/840), 0, (5571977/312500000), (3848656891/2000000000), (371093750000000000000/2104734237532897432203), 2⟩],
   (137357406695137701569/240215707733040000000)⟩

theorem checked2 : input2.check 15 strip372Cell2 strip372Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(13/16),
   [0],
   [⟨7, (2216225409135087/5000000000000000), (373/840), 0, (29243593/1250000000), (3848656891/2000000000), (371093750000000000000/2104734237532897432203), 2⟩],
   [⟨7, (2216225409135087/5000000000000000), (373/840), (1/2), (5168815879/10000000000), (3848656891/2000000000), (917968750000000000000/2104734237532897432203), 3⟩],
   (1251434098898849321875000000000000000000/2189142106049242283020952250052170834573)⟩

theorem checked3 : input3.check 15 strip372Cell3 strip372Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip372Box1.domain 15)
  | 2 => some ⟨strip372Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip372Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip372Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip372
