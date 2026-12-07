module

public import Seventeen.CountPlacement.Strip229

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip229

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (229/840), (23/84), (-1/2), (-530635427/1250000000), (18385439251/10000000000), (-60625000000000000000/96523556061049842417), 3⟩],
   [⟨4, (229/840), (23/84), 0, (343218447/10000000000), (18385439251/10000000000), (-3125000000000000000/8774868732822712947), 3⟩],
   (-45352240591164575859928464883142886873/37892091827772271784492187500000000000)⟩

theorem checked0 : input0.check 17 strip229Cell0 strip229Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (229/840), (23/84), 0, (343218447/10000000000), (18385439251/10000000000), (-3125000000000000000/8774868732822712947), 3⟩],
   [⟨4, (229/840), (23/84), (1/8), (785372053/5000000000), (18385439251/10000000000), (-27812500000000000000/96523556061049842417), 2⟩],
   (-12479110317757125000000/12610488160282612049879)⟩

theorem checked1 : input1.check 17 strip229Cell1 strip229Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (229/840), (23/84), (1/8), (785372053/5000000000), (18385439251/10000000000), (-27812500000000000000/96523556061049842417), 2⟩],
   [⟨4, (229/840), (23/84), (3/16), (2193941127/10000000000), (18385439251/10000000000), (-24531250000000000000/96523556061049842417), 2⟩],
   (-11205145341228726562500/12610488160282612049879)⟩

theorem checked2 : input2.check 17 strip229Cell2 strip229Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (229/840), (153/560), (-13/16), (-7637346307/10000000000), (4593242371/2500000000), (-32000000000000000000000/128610786371372001207203), 2⟩],
   [⟨5, (229/840), (153/560), (-3/4), (-69910249/100000000), (4593242371/2500000000), (-27625000000000000000000/128610786371372001207203), 2⟩],
   (-4331297892394375000000/5593866252737804972411)⟩

theorem checked3 : input3.check 17 strip229Cell3 strip229Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (153/560), (23/84), (-13/16), (-3821007929/5000000000), (18385439251/10000000000), (-24531250000000000000/96523556061049842417), 2⟩],
   [⟨5, (153/560), (23/84), (-3/4), (-1399527789/2000000000), (18385439251/10000000000), (-21250000000000000000/96523556061049842417), 2⟩],
   (-87160171784054687500/110045140715021328861)⟩

theorem checked4 : input4.check 17 strip229Cell4 strip229Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (229/840), (23/84), (-3/4), (-7103501747/10000000000), (18385439251/10000000000), (-21250000000000000000/96523556061049842417), 2⟩],
   [⟨5, (229/840), (23/84), (-1/2), (-560252313/1250000000), (18385439251/10000000000), (-8125000000000000000/96523556061049842417), 2⟩],
   (-221294838758762975904480573/315262204007065301246975000)⟩

theorem checked5 : input5.check 17 strip229Cell5 strip229Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip229Box0.domain 17)
  | 0 => some ⟨strip229Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip229Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip229Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip229Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip229Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip229Cell5, input5.certify checked5⟩
  | _ => none

theorem covers0 : strip229Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip229
