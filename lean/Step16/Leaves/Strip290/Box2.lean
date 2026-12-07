module

public import Step16.CountPlacement.Strip290

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip290

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(49/64),
   [(3/2)],
   [⟨6, (29/84), (97/280), (-1/2), (-74592109/156250000), (4758317101/2500000000), (-2500000/111027399), 2⟩],
   [⟨6, (29/84), (97/280), 0, (515277701/10000000000), (4758317101/2500000000), (32000000000000000000000/133232878828033308219707), 3⟩],
   (1340472000000/1516672249697)⟩

theorem checked8 : input8.check 16 strip290Cell8 strip290Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (29/84), (97/280), 0, (515277701/10000000000), (4758317101/2500000000), (32000000000000000000000/133232878828033308219707), 3⟩],
   [⟨6, (29/84), (97/280), (1/2), (2735920437/5000000000), (4758317101/2500000000), (67000000000000000000000/133232878828033308219707), 4⟩],
   (31849359722609122953/32686901933125000000)⟩

theorem checked9 : input9.check 16 strip290Cell9 strip290Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip290Box2.domain 16)
  | 8 => some ⟨strip290Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip290Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip290Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip290
