module

public import Step15.CountPlacement.Strip268

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip268

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input19 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (67/210), (269/840), (-5/8), (-6081349577/10000000000), (4517524809/2500000000), (-250000000000000000000/1054089122019406866687), 2⟩],
   [⟨5, (67/210), (269/840), (-1/2), (-601396507/1250000000), (4517524809/2500000000), (-531250000000000000000/3162267366058220600061), 2⟩],
   (-1150658108082100337992312370701888377/2318312886822858340523925781250000000)⟩

theorem checked19 : input19.check 15 strip268Cell19 strip268Box2.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (67/210), (269/840), (-1/2), (-601396507/1250000000), (4517524809/2500000000), (-531250000000000000000/3162267366058220600061), 2⟩],
   [⟨5, (67/210), (269/840), (-3/8), (-1763076719/5000000000), (4517524809/2500000000), (-312500000000000000000/3162267366058220600061), 2⟩],
   (-1335355958942578125000/4747904792213213881393)⟩

theorem checked20 : input20.check 15 strip268Cell20 strip268Box2.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(51/64),
   [(3/2)],
   [⟨5, (67/210), (269/840), (-3/8), (-1763076719/5000000000), (4517524809/2500000000), (-312500000000000000000/3162267366058220600061), 2⟩],
   [⟨5, (67/210), (269/840), (-5/16), (-89998663/312500000), (4517524809/2500000000), (-203125000000000000000/3162267366058220600061), 2⟩],
   (-74882269103906250000/431627708383019443763)⟩

theorem checked21 : input21.check 15 strip268Cell21 strip268Box2.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (67/210), (269/840), (-5/16), (-89998663/312500000), (4517524809/2500000000), (-203125000000000000000/3162267366058220600061), 2⟩],
   [⟨5, (67/210), (269/840), (-1/4), (-1116161947/5000000000), (4517524809/2500000000), (-31250000000000000000/1054089122019406866687), 2⟩],
   (-23106117812695312500/365223445554862606261)⟩

theorem checked22 : input22.check 15 strip268Cell22 strip268Box2.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (67/210), (269/840), (-1/4), (-1116161947/5000000000), (4517524809/2500000000), (-31250000000000000000/1054089122019406866687), 2⟩],
   [⟨5, (67/210), (269/840), 0, (71341043/2000000000), (4517524809/2500000000), (429687500000000000000/3952834208421011474463), 2⟩],
   (75528965968398441023/198478947072120000000)⟩

theorem checked23 : input23.check 15 strip268Cell23 strip268Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip268Box2.domain 15)
  | 19 => some ⟨strip268Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip268Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip268Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip268Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip268Cell23, input23.certify checked23⟩
  | _ => none

theorem covers2 : strip268Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip268
