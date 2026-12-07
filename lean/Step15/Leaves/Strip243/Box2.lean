module

public import Step15.CountPlacement.Strip243

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip243

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(29/32),
   [1],
   [⟨4, (81/280), (61/210), (-1/2), (-4598093563/10000000000), (17582652243/10000000000), (-60000000000000000000000/123078565675149205158863), 3⟩],
   [⟨4, (81/280), (61/210), (-3/8), (-689936307/2000000000), (17582652243/10000000000), (-51250000000000000000000/123078565675149205158863), 3⟩],
   (-503083999470139698399045459176128553/409381575591448666620000000000000000)⟩

theorem checked3 : input3.check 15 strip243Cell3 strip243Box2.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (81/280), (61/210), (-3/8), (-689936307/2000000000), (17582652243/10000000000), (-51250000000000000000000/123078565675149205158863), 3⟩],
   [⟨4, (81/280), (61/210), (-1/4), (-566694877/2500000000), (17582652243/10000000000), (-2500000000000000000000/7239915627949953244639), 2⟩],
   (-7064347446406250000/6823026259857477777)⟩

theorem checked4 : input4.check 15 strip243Cell4 strip243Box2.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (81/280), (61/210), (-1/4), (-566694877/2500000000), (17582652243/10000000000), (-2500000000000000000000/7239915627949953244639), 2⟩],
   [⟨4, (81/280), (61/210), 0, (90642811/5000000000), (17582652243/10000000000), (-25000000000000000000000/123078565675149205158863), 2⟩],
   (-1070046784843802219346361/1637526302365794666480000)⟩

theorem checked5 : input5.check 15 strip243Cell5 strip243Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip243Box2.domain 15)
  | 3 => some ⟨strip243Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip243Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip243Cell5, input5.certify checked5⟩
  | _ => none

theorem covers2 : strip243Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip243
