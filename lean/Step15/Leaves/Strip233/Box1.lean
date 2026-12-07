module

public import Step15.CountPlacement.Strip233

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip233

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(55/64),
   [(5/4)],
   [⟨4, (233/840), (39/140), (-3/4), (-1722969207/2500000000), (17362433057/10000000000), (-32500000000000000000000/60768515690996790117581), 3⟩],
   [⟨4, (233/840), (39/140), (-1/2), (-2307275259/5000000000), (17362433057/10000000000), (-23750000000000000000000/60768515690996790117581), 3⟩],
   (-340757216819200932158812578105011104703/290070608500635029001500000000000000000)⟩

theorem checked5 : input5.check 15 strip233Cell5 strip233Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨4, (233/840), (39/140), (-1/2), (-2307275259/5000000000), (17362433057/10000000000), (-23750000000000000000000/60768515690996790117581), 3⟩],
   [⟨4, (233/840), (39/140), (-3/8), (-106997067/312500000), (17362433057/10000000000), (-19375000000000000000000/60768515690996790117581), 2⟩],
   (-569865219656250000000/580141217001270058003)⟩

theorem checked6 : input6.check 15 strip233Cell6 strip233Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(55/64),
   [(3/2)],
   [⟨4, (233/840), (39/140), (-3/8), (-106997067/312500000), (17362433057/10000000000), (-19375000000000000000000/60768515690996790117581), 2⟩],
   [⟨4, (233/840), (39/140), (-5/16), (-1408933677/5000000000), (17362433057/10000000000), (-17187500000000000000000/60768515690996790117581), 2⟩],
   (-517343298603906250000/580141217001270058003)⟩

theorem checked7 : input7.check 15 strip233Cell7 strip233Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (233/840), (39/140), (-5/16), (-1408933677/5000000000), (17362433057/10000000000), (-17187500000000000000000/60768515690996790117581), 2⟩],
   [⟨4, (233/840), (39/140), (-1/4), (-44112549/200000000), (17362433057/10000000000), (-15000000000000000000000/60768515690996790117581), 2⟩],
   (-454152031131640625000/580141217001270058003)⟩

theorem checked8 : input8.check 15 strip233Cell8 strip233Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (233/840), (39/140), (-1/4), (-44112549/200000000), (17362433057/10000000000), (-15000000000000000000000/60768515690996790117581), 2⟩],
   [⟨4, (233/840), (39/140), 0, (36251023/1250000000), (17362433057/10000000000), (-6250000000000000000000/60768515690996790117581), 2⟩],
   (-637222004662705972743597/928225947202032092804800)⟩

theorem checked9 : input9.check 15 strip233Cell9 strip233Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip233Box1.domain 15)
  | 5 => some ⟨strip233Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip233Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip233Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip233Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip233Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip233Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip233
