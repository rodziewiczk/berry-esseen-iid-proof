module

public import Step15.CountPlacement.Strip233

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip233

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(55/64),
   [(5/4)],
   [⟨4, (233/840), (39/140), (-3/4), (-1722969207/2500000000), (17362433057/10000000000), (-32500000000000000000000/60768515690996790117581), 3⟩],
   [⟨4, (233/840), (39/140), (-1/2), (-2307275259/5000000000), (17362433057/10000000000), (-23750000000000000000000/60768515690996790117581), 3⟩],
   (-3068552651247429519957065115298215136407/2610116018083677701429500000000000000000)⟩

theorem checked0 : input0.check 15 strip233Cell0 strip233Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨4, (233/840), (39/140), (-1/2), (-2307275259/5000000000), (17362433057/10000000000), (-23750000000000000000000/60768515690996790117581), 3⟩],
   [⟨4, (233/840), (39/140), (-3/8), (-106997067/312500000), (17362433057/10000000000), (-19375000000000000000000/60768515690996790117581), 2⟩],
   (-5128786976906250000000/5220232036167355402859)⟩

theorem checked1 : input1.check 15 strip233Cell1 strip233Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [(3/2)],
   [⟨4, (233/840), (39/140), (-3/8), (-106997067/312500000), (17362433057/10000000000), (-19375000000000000000000/60768515690996790117581), 2⟩],
   [⟨4, (233/840), (39/140), (-5/16), (-1408933677/5000000000), (17362433057/10000000000), (-17187500000000000000000/60768515690996790117581), 2⟩],
   (-4656089687435156250000/5220232036167355402859)⟩

theorem checked2 : input2.check 15 strip233Cell2 strip233Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (233/840), (39/140), (-5/16), (-1408933677/5000000000), (17362433057/10000000000), (-17187500000000000000000/60768515690996790117581), 2⟩],
   [⟨4, (233/840), (39/140), (-1/4), (-44112549/200000000), (17362433057/10000000000), (-15000000000000000000000/60768515690996790117581), 2⟩],
   (-4087368280184765625000/5220232036167355402859)⟩

theorem checked3 : input3.check 15 strip233Cell3 strip233Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (233/840), (39/140), (-1/4), (-44112549/200000000), (17362433057/10000000000), (-15000000000000000000000/60768515690996790117581), 2⟩],
   [⟨4, (233/840), (39/140), 0, (36251023/1250000000), (17362433057/10000000000), (-6250000000000000000000/60768515690996790117581), 2⟩],
   (-5734998041964353754692373/8352371257867768644574400)⟩

theorem checked4 : input4.check 15 strip233Cell4 strip233Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip233Box0.domain 15)
  | 0 => some ⟨strip233Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip233Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip233Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip233Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip233Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip233Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip233
