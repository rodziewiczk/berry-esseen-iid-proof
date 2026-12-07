module

public import Step16.CountPlacement.Strip253

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip253

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (253/840), (127/420), 0, (5622437/156250000), (9185787109/5000000000), (-22000000000/48225382317), 3⟩],
   [⟨4, (253/840), (127/420), (1/8), (395522093/2500000000), (9185787109/5000000000), (-18718750000/48225382317), 3⟩],
   (-14649114752937290116445580429901854309/12214168193943863531406250000000000000)⟩

theorem checked0 : input0.check 16 strip253Cell0 strip253Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (253/840), (169/560), (1/8), (840716213/5000000000), (18361311367/10000000000), (-12312500000/32132294887), 3⟩],
   [⟨4, (253/840), (169/560), (3/16), (144163917/625000000), (18361311367/10000000000), (-11218750000/32132294887), 3⟩],
   (-6794781053116656250000/6104978912615023969671)⟩

theorem checked1 : input1.check 16 strip253Cell1 strip253Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (169/560), (127/420), (1/8), (67526163/400000000), (9185787109/5000000000), (-18718750000/48225382317), 3⟩],
   [⟨4, (169/560), (127/420), (3/16), (289162901/1250000000), (9185787109/5000000000), (-17078125000/48225382317), 3⟩],
   (-430668314959681640625/382596854200484850979)⟩

theorem checked2 : input2.check 16 strip253Cell2 strip253Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨5, (253/840), (169/560), (-13/16), (-7770112799/10000000000), (18361311367/10000000000), (-11218750000/32132294887), 3⟩],
   [⟨5, (253/840), (169/560), (-3/4), (-7158496031/10000000000), (18361311367/10000000000), (-10125000000/32132294887), 2⟩],
   (-6204800748818218750000/6104978912615023969671)⟩

theorem checked3 : input3.check 16 strip253Cell3 strip253Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨5, (169/560), (127/420), (-13/16), (-3884983291/5000000000), (9185787109/5000000000), (-17078125000/48225382317), 3⟩],
   [⟨5, (169/560), (127/420), (-3/4), (-7160016747/10000000000), (9185787109/5000000000), (-15437500000/48225382317), 2⟩],
   (-393994951735833984375/382596854200484850979)⟩

theorem checked4 : input4.check 16 strip253Cell4 strip253Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (253/840), (127/420), (-3/4), (-3628671797/5000000000), (9185787109/5000000000), (-15437500000/48225382317), 2⟩],
   [⟨5, (253/840), (127/420), (-1/2), (-47560961/100000000), (9185787109/5000000000), (-8875000000/48225382317), 2⟩],
   (-3515600248868842270942154013/5503215621463347152710400000)⟩

theorem checked5 : input5.check 16 strip253Cell5 strip253Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip253Box0.domain 16)
  | 0 => some ⟨strip253Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip253Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip253Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip253Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip253Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip253Cell5, input5.certify checked5⟩
  | _ => none

theorem covers0 : strip253Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip253
