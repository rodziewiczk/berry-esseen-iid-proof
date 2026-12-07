module

public import Seventeen.CountPlacement.Strip290

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip290

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨5, (29/84), (97/280), 0, (36039289/2000000000), (2452380501/1250000000), (-207500000000000000000/457777693414523280183), 3⟩],
   [⟨5, (29/84), (97/280), (1/8), (1414360527/10000000000), (2452380501/1250000000), (-535000000000000000000/1373333080243569840549), 3⟩],
   (-9019322816044613078717211531458508017/7580297445509378540500000000000000000)⟩

theorem checked0 : input0.check 17 strip290Cell0 strip290Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨5, (29/84), (83/240), (1/8), (1519140519/10000000000), (19611106193/10000000000), (-11312500000000000000000/29416659288424380076599), 3⟩],
   [⟨5, (29/84), (83/240), (3/16), (429909293/2000000000), (19611106193/10000000000), (-10375000000000000000000/29416659288424380076599), 3⟩],
   (-344075039882223750000/311510912470935939839)⟩

theorem checked1 : input1.check 17 strip290Cell1 strip290Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨5, (83/240), (97/280), (1/8), (1526884797/10000000000), (2452380501/1250000000), (-535000000000000000000/1373333080243569840549), 3⟩],
   [⟨5, (83/240), (97/280), (3/16), (2157314349/10000000000), (2452380501/1250000000), (-163750000000000000000/457777693414523280183), 3⟩],
   (-8336595156875000000/7461484005924592043)⟩

theorem checked2 : input2.check 17 strip290Cell2 strip290Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨6, (29/84), (97/280), (-13/16), (-8062348803/10000000000), (2452380501/1250000000), (-163750000000000000000/457777693414523280183), 3⟩],
   [⟨6, (29/84), (97/280), (-3/4), (-3729533263/5000000000), (2452380501/1250000000), (-447500000000000000000/1373333080243569840549), 2⟩],
   (-15354853763226250000/15160594891018757081)⟩

theorem checked3 : input3.check 17 strip290Cell3 strip290Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨6, (29/84), (97/280), (-3/4), (-3729533263/5000000000), (2452380501/1250000000), (-447500000000000000000/1373333080243569840549), 2⟩],
   [⟨6, (29/84), (97/280), (-1/2), (-4988666281/10000000000), (2452380501/1250000000), (-272500000000000000000/1373333080243569840549), 2⟩],
   (-9260518812028750000/15160594891018757081)⟩

theorem checked4 : input4.check 17 strip290Cell4 strip290Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (29/84), (97/280), (-1/2), (-4988666281/10000000000), (2452380501/1250000000), (-272500000000000000000/1373333080243569840549), 2⟩],
   [⟨6, (29/84), (97/280), 0, (101407591/10000000000), (2452380501/1250000000), (125000000000000000000/2215053355697613413773), 2⟩],
   (33511800000/137879295427)⟩

theorem checked5 : input5.check 17 strip290Cell5 strip290Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (29/84), (97/280), 0, (101407591/10000000000), (2452380501/1250000000), (125000000000000000000/2215053355697613413773), 2⟩],
   [⟨6, (29/84), (97/280), (1/4), (2638066333/10000000000), (2452380501/1250000000), (12625000000000000000000/68666654026626015826963), 2⟩],
   (1072377600000/1516672249697)⟩

theorem checked6 : input6.check 17 strip290Cell6 strip290Box0.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(27/32),
   [0],
   [⟨6, (29/84), (97/280), (1/4), (2638066333/10000000000), (2452380501/1250000000), (12625000000000000000000/68666654026626015826963), 2⟩],
   [⟨6, (29/84), (97/280), (1/2), (2558031911/5000000000), (2452380501/1250000000), (21375000000000000000000/68666654026626015826963), 3⟩],
   (534875575838002847721/473960078030312500000)⟩

theorem checked7 : input7.check 17 strip290Cell7 strip290Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip290Box0.domain 17)
  | 0 => some ⟨strip290Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip290Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip290Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip290Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip290Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip290Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip290Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip290Cell7, input7.certify checked7⟩
  | _ => none

theorem covers0 : strip290Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip290
