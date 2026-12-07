module

public import Step16.CountPlacement.Strip296

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip296

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨6, (37/105), (99/280), (-3/4), (-3740303261/5000000000), (9561562079/5000000000), (-7125000000/33465467273), 2⟩],
   [⟨6, (37/105), (99/280), (-1/2), (-4889608123/10000000000), (9561562079/5000000000), (-2750000000/33465467273), 2⟩],
   (-6823275452833212966558998571889093877/29533869288877000568832000000000000000)⟩

theorem checked2 : input2.check 16 strip296Cell2 strip296Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨6, (37/105), (99/280), (-1/2), (-4889608123/10000000000), (9561562079/5000000000), (-2750000000/33465467273), 2⟩],
   [⟨6, (37/105), (99/280), (-1/4), (-2270665177/10000000000), (9561562079/5000000000), (81250000000000000000/1673273364000418318341), 2⟩],
   (205085234375/1001602523279)⟩

theorem checked3 : input3.check 16 strip296Cell3 strip296Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (37/105), (99/280), (-1/4), (-2270665177/10000000000), (9561562079/5000000000), (81250000000000000000/1673273364000418318341), 2⟩],
   [⟨6, (37/105), (99/280), 0, (33112009/1000000000), (9561562079/5000000000), (100000000000000000000/557757788000139439447), 2⟩],
   (211879356708792583713/641025614898560000000)⟩

theorem checked4 : input4.check 16 strip296Cell4 strip296Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip296Box1.domain 16)
  | 2 => some ⟨strip296Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip296Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip296Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip296Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip296
