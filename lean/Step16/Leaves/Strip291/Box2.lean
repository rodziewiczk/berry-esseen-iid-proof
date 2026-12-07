module

public import Step16.CountPlacement.Strip291

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip291

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(49/64),
   [(3/2)],
   [⟨6, (97/280), (73/210), (-1/2), (-191815959/400000000), (3809714281/2000000000), (-3250000000/100004999871), 2⟩],
   [⟨6, (97/280), (73/210), 0, (24110281/500000000), (3809714281/2000000000), (23000000000000000000000/100004999892025001249973), 3⟩],
   (714918400000/844648868421)⟩

theorem checked7 : input7.check 16 strip291Cell7 strip291Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (97/280), (73/210), 0, (24110281/500000000), (3809714281/2000000000), (23000000000000000000000/100004999892025001249973), 3⟩],
   [⟨6, (97/280), (73/210), (1/2), (5441743573/10000000000), (3809714281/2000000000), (49250000000000000000000/100004999892025001249973), 3⟩],
   (204523660873202092499/211162217105250000000)⟩

theorem checked8 : input8.check 16 strip291Cell8 strip291Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip291Box2.domain 16)
  | 7 => some ⟨strip291Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip291Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip291Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip291
