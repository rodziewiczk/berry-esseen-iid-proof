module

public import Seventeen.CountPlacement.Strip234

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip234

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (39/140), (47/168), (-1/2), (-183932431/400000000), (18507885033/10000000000), (-6718750000000000000000/48583198205347936838631), 2⟩],
   [⟨5, (39/140), (47/168), 0, (152126743/2500000000), (18507885033/10000000000), (5125000000000000000000/38866558572946297809777), 2⟩],
   (51152500000/87417738291)⟩

theorem checked8 : input8.check 17 strip234Cell8 strip234Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (39/140), (47/168), 0, (152126743/2500000000), (18507885033/10000000000), (5125000000000000000000/38866558572946297809777), 2⟩],
   [⟨5, (39/140), (47/168), (1/2), (5627524197/10000000000), (18507885033/10000000000), (15625000000000000000000/38866558572946297809777), 3⟩],
   (2525649292046044157/1748354765820000000)⟩

theorem checked9 : input9.check 17 strip234Cell9 strip234Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip234Box2.domain 17)
  | 8 => some ⟨strip234Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip234Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip234Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip234
