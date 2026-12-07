module

public import Step16.CountPlacement.Strip294

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip294

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (7/20), (59/168), (-1/2), (-970905629/2000000000), (9546847137/5000000000), (-390625000/6265118433), 2⟩],
   [⟨6, (7/20), (59/168), 0, (38875537/1000000000), (9546847137/5000000000), (80000000000000000000000/400967579796100241894949), 2⟩],
   (319160000000/434042336637)⟩

theorem checked7 : input7.check 16 strip294Cell7 strip294Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (7/20), (59/168), 0, (38875537/1000000000), (9546847137/5000000000), (80000000000000000000000/400967579796100241894949), 2⟩],
   [⟨6, (7/20), (59/168), (1/2), (267860453/500000000), (9546847137/5000000000), (185000000000000000000000/400967579796100241894949), 3⟩],
   (6538051668880097/6889560899000000)⟩

theorem checked8 : input8.check 16 strip294Cell8 strip294Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip294Box2.domain 16)
  | 7 => some ⟨strip294Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip294Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip294Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip294
