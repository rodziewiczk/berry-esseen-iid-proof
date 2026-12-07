module

public import Step15.CountPlacement.Strip364

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip364

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨6, (13/30), (1457/3360), 0, 0, (2399194931/1250000000), (-35312500000000000000000/134354916115117348923811), 2⟩, ⟨6, (1457/3360), (243/560), 0, 0, (9597549811/5000000000), (-3562500000000000000000/13436569732723923531109), 2⟩, ⟨6, (243/560), (1459/3360), 0, 0, (19196632751/10000000000), (-35937500000000000000000/134376429251775057868087), 2⟩, ⟨6, (1459/3360), (73/168), 0, 0, (19198158837/10000000000), (-566406250000000000000/2099798622414110152311), 2⟩],
   [⟨6, (13/30), (73/168), (1/2), (250613131/500000000), (19198158837/10000000000), (-19531250000000000000/2099798622414110152311), 2⟩],
   0⟩

theorem checked0 : input0.check 15 strip364Cell0 strip364Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(25/32),
   [(3/2)],
   [⟨7, (13/30), (73/168), (-1/2), (-4902057677/10000000000), (19198158837/10000000000), (-19531250000000000000/2099798622414110152311), 2⟩],
   [⟨7, (13/30), (73/168), 0, (336916189/10000000000), (19198158837/10000000000), (117187500000000000000/466621916186279971439), 3⟩],
   (3736842906862757439/10951337310290000000)⟩

theorem checked1 : input1.check 15 strip364Cell1 strip364Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip364Box0.domain 15)
  | 0 => some ⟨strip364Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip364Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip364Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip364
