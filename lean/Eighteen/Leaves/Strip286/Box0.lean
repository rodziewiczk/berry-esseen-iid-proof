module

public import Eighteen.CountPlacement.Strip286

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip286

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(9/8),
   [0],
   [⟨5, (143/420), (41/120), (1/4), (2973263989/10000000000), (5030376477/2500000000), (-40000000000000000000/89428915145202575207), 3⟩],
   [⟨5, (143/420), (41/120), (1/2), (2800037759/5000000000), (5030376477/2500000000), (-260000000000000000000/804860236306823176863), 2⟩],
   (-336177808702824292395187567233951/322668882603405539550781250000000)⟩

theorem checked0 : input0.check 18 strip286Cell0 strip286Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (143/420), (41/120), (-1/2), (-4997055249/10000000000), (5030376477/2500000000), (-260000000000000000000/804860236306823176863), 3⟩],
   [⟨6, (143/420), (191/560), 0, 0, (4022611473/2000000000), (-812500000000000000000/11732616795271196524581), 2⟩, ⟨6, (191/560), (41/120), 0, 0, (5030376477/2500000000), (-20000000000000000000/268286745435607725621), 2⟩],
   (-24300822339843750/111832070573684923)⟩

theorem checked1 : input1.check 18 strip286Cell1 strip286Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (143/420), (191/560), 0, 0, (4022611473/2000000000), (-812500000000000000000/11732616795271196524581), 2⟩, ⟨6, (191/560), (41/120), 0, 0, (5030376477/2500000000), (-20000000000000000000/268286745435607725621), 2⟩],
   [⟨6, (143/420), (41/120), (1/4), (124274641/500000000), (5030376477/2500000000), (6250000000000000000/125759411949487267457), 2⟩],
   (42727545000000/187704385416119)⟩

theorem checked2 : input2.check 18 strip286Cell2 strip286Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨6, (143/420), (41/120), (1/4), (124274641/500000000), (5030376477/2500000000), (6250000000000000000/125759411949487267457), 2⟩],
   [⟨6, (143/420), (41/120), (1/2), (4998772691/10000000000), (5030376477/2500000000), (21875000000000000000/125759411949487267457), 2⟩],
   (10053540000000/14438798878163)⟩

theorem checked3 : input3.check 18 strip286Cell3 strip286Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨7, (143/420), (41/120), (-1/2), (-2175809951/5000000000), (5030376477/2500000000), (21875000000000000000/125759411949487267457), 2⟩],
   [⟨7, (143/420), (41/120), 0, (1100894357/10000000000), (5030376477/2500000000), (53125000000000000000/125759411949487267457), 3⟩],
   (15508397287420907814/14664405110634296875)⟩

theorem checked4 : input4.check 18 strip286Cell4 strip286Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip286Box0.domain 18)
  | 0 => some ⟨strip286Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip286Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip286Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip286Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip286Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip286Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip286
