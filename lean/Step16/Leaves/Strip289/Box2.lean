module

public import Step16.CountPlacement.Strip289

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip289

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(49/64),
   [(3/2)],
   [⟨6, (289/840), (29/84), (-1/2), (-2375734049/5000000000), (3803566771/2000000000), (-1250000000/99843627723), 2⟩],
   [⟨6, (289/840), (29/84), 0, (549335379/10000000000), (3803566771/2000000000), (3125000000000000000000/12480453468003120113367), 3⟩],
   (697045440000000/756475516060301)⟩

theorem checked11 : input11.check 16 strip289Cell11 strip289Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (289/840), (29/84), 0, (549335379/10000000000), (3803566771/2000000000), (3125000000000000000000/12480453468003120113367), 3⟩],
   [⟨6, (289/840), (29/84), (1/2), (5502920053/10000000000), (3803566771/2000000000), (6406250000000000000000/12480453468003120113367), 4⟩],
   (463971354340062886191/472797197537688125000)⟩

theorem checked12 : input12.check 16 strip289Cell12 strip289Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip289Box2.domain 16)
  | 11 => some ⟨strip289Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip289Cell12, input12.certify checked12⟩
  | _ => none

theorem covers2 : strip289Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip289
