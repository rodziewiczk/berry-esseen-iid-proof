module

public import Eighteen.CountPlacement.Strip258

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip258

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input17 : CountLeafInput :=
  ⟨(49/64),
   [(3/2)],
   [⟨6, (43/140), (37/120), (-1/2), (-2324617789/5000000000), (19592728243/10000000000), (-250000000000000000000/9796364121095943723873), 2⟩],
   [⟨6, (43/140), (37/120), 0, (644749659/10000000000), (19592728243/10000000000), (11250000000000000000/48981820616097865463), 3⟩],
   (18431490000000/19241204216887)⟩

theorem checked17 : input17.check 18 strip258Cell17 strip258Box2.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (43/140), (37/120), 0, (644749659/10000000000), (19592728243/10000000000), (11250000000000000000/48981820616097865463), 3⟩],
   [⟨6, (43/140), (37/120), (1/2), (5627665399/10000000000), (19592728243/10000000000), (23750000000000000000/48981820616097865463), 3⟩],
   (53117833724342788261/48103010542217500000)⟩

theorem checked18 : input18.check 18 strip258Cell18 strip258Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip258Box2.domain 18)
  | 17 => some ⟨strip258Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip258Cell18, input18.certify checked18⟩
  | _ => none

theorem covers2 : strip258Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip258
