module

public import Step15.CountPlacement.Strip290

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip290

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (29/84), (97/280), (-1/2), (-4947151027/10000000000), (2303610361/1250000000), (-162500000000000000000/430007267299679725593), 3⟩],
   [⟨5, (29/84), (83/240), 0, 0, (1842142661/1000000000), (-312500000000000000000/3070237768164650638481), 2⟩, ⟨5, (83/240), (97/280), 0, 0, (2303610361/1250000000), (-137500000000000000000/1290021801899039176779), 2⟩],
   (-408887317835347218818620027603746131379/1347275039003901382925000000000000000000)⟩

theorem checked2 : input2.check 15 strip290Cell2 strip290Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (29/84), (83/240), 0, 0, (1842142661/1000000000), (-312500000000000000000/3070237768164650638481), 2⟩, ⟨5, (83/240), (97/280), 0, 0, (2303610361/1250000000), (-137500000000000000000/1290021801899039176779), 2⟩],
   [⟨5, (29/84), (97/280), (1/8), (123641669/1000000000), (2303610361/1250000000), (-50000000000000000000/1290021801899039176779), 2⟩],
   (-452947749187500000/4899181960014186847)⟩

theorem checked3 : input3.check 15 strip290Cell3 strip290Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (29/84), (83/240), (1/8), (266569187/2000000000), (1842142661/1000000000), (-312500000000000000000/9210713304493951915443), 2⟩],
   [⟨5, (29/84), (83/240), (3/16), (983650293/5000000000), (1842142661/1000000000), 0, 2⟩],
   (25133850000/1516672249697)⟩

theorem checked4 : input4.check 15 strip290Cell4 strip290Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (83/240), (97/280), (1/8), (663992517/5000000000), (2303610361/1250000000), (-50000000000000000000/1290021801899039176779), 2⟩],
   [⟨5, (83/240), (97/280), (3/16), (1962429133/10000000000), (2303610361/1250000000), (-6250000000000000000/1290021801899039176779), 2⟩],
   0⟩

theorem checked5 : input5.check 15 strip290Cell5 strip290Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(57/64),
   [(-1/8), (823/512)],
   [⟨5, (29/84), (97/280), (3/16), (935277601/5000000000), (2303610361/1250000000), (-6250000000000000000/1290021801899039176779), 2⟩],
   [⟨5, (29/84), (97/280), (1/4), (626199477/2500000000), (2303610361/1250000000), (39062500000000000000/1343772710594251138761), 2⟩],
   (201070800000/1516672249697)⟩

theorem checked6 : input6.check 15 strip290Cell6 strip290Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨5, (29/84), (97/280), (1/4), (626199477/2500000000), (2303610361/1250000000), (39062500000000000000/1343772710594251138761), 2⟩],
   [⟨5, (29/84), (97/280), (1/2), (5028275953/10000000000), (2303610361/1250000000), (664062500000000000000/4031318131782753416283), 2⟩],
   (342853974497773637577/947920156060625000000)⟩

theorem checked7 : input7.check 15 strip290Cell7 strip290Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip290Box1.domain 15)
  | 2 => some ⟨strip290Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip290Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip290Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip290Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip290Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip290Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip290Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip290
