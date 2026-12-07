module

public import Seventeen.CountPlacement.Strip273

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip273

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (13/40), (137/420), (-1/2), (-2356740457/5000000000), (4832464589/2500000000), (-250000000000000000000/10682290143565256648817), 2⟩],
   [⟨6, (13/40), (137/420), 0, (144803917/2500000000), (4832464589/2500000000), (47750000000000000000000/202963512771081711278931), 3⟩],
   (758005000000/821997861399)⟩

theorem checked9 : input9.check 17 strip273Cell9 strip273Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (13/40), (137/420), 0, (144803917/2500000000), (4832464589/2500000000), (47750000000000000000000/202963512771081711278931), 3⟩],
   [⟨6, (13/40), (137/420), (1/2), (2774973739/5000000000), (4832464589/2500000000), (100250000000000000000000/202963512771081711278931), 4⟩],
   (320929358096102413/228332739277500000)⟩

theorem checked10 : input10.check 17 strip273Cell10 strip273Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip273Box2.domain 17)
  | 9 => some ⟨strip273Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip273Cell10, input10.certify checked10⟩
  | _ => none

theorem covers2 : strip273Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip273
