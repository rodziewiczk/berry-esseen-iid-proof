module

public import Seventeen.CountPlacement.Strip231

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip231

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (11/40), (29/105), (-3/4), (-3563333457/5000000000), (9217453621/5000000000), (-34000000000000000000/140775655289132379369), 2⟩],
   [⟨5, (11/40), (29/105), (-5/8), (-72962793/125000000), (9217453621/5000000000), (-269000000000000000000/1548532208180456173059), 2⟩],
   (-1754856709245744418816671892189444551/2931084026072720721775000000000000000)⟩

theorem checked5 : input5.check 17 strip231Cell5 strip231Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (11/40), (29/105), (-5/8), (-72962793/125000000), (9217453621/5000000000), (-269000000000000000000/1548532208180456173059), 2⟩],
   [⟨5, (11/40), (29/105), (-1/2), (-283256599/625000000), (9217453621/5000000000), (-4000000000000000000/37769078248303809099), 2⟩],
   (-41109613814062500000/117243361042908828871)⟩

theorem checked6 : input6.check 17 strip231Cell6 strip231Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (11/40), (29/105), (-1/2), (-283256599/625000000), (9217453621/5000000000), (-4000000000000000000/37769078248303809099), 2⟩],
   [⟨5, (11/40), (29/105), (-1/4), (-1900069517/10000000000), (9217453621/5000000000), (5750000000000000000000/193566526065896577479739), 2⟩],
   (119685000000/712190272453)⟩

theorem checked7 : input7.check 17 strip231Cell7 strip231Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (11/40), (29/105), (-1/4), (-1900069517/10000000000), (9217453621/5000000000), (5750000000000000000000/193566526065896577479739), 2⟩],
   [⟨5, (11/40), (29/105), 0, (720047769/10000000000), (9217453621/5000000000), (32000000000000000000000/193566526065896577479739), 2⟩],
   (21542133770026883/61395713142500000)⟩

theorem checked8 : input8.check 17 strip231Cell8 strip231Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip231Box1.domain 17)
  | 5 => some ⟨strip231Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip231Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip231Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip231Cell8, input8.certify checked8⟩
  | _ => none

theorem covers1 : strip231Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip231
