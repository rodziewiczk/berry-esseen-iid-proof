module

public import Step15.CountPlacement.Strip340

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip340

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (17/42), (1361/3360), 0, 0, (3802522631/2000000000), (-5312500000000000000000/133088292062937199748543), 2⟩, ⟨6, (1361/3360), (227/560), 0, 0, (3802967759/2000000000), (-375000000000000000000/8873591436598903473599), 2⟩, ⟨6, (227/560), (1363/3360), 0, 0, (4754264297/2500000000), (-1484375000000000000000/33279850077641754796587), 2⟩, ⟨6, (1363/3360), (341/840), 0, 0, (1188704271/625000000), (-390625000000000000000/8320929896730475062227), 2⟩],
   [⟨6, (17/42), (341/840), (1/2), (2470483551/5000000000), (1188704271/625000000), (898437500000000000000/4160464949213526865527), 3⟩],
   (659442800273322429/927153381400000000)⟩

theorem checked5 : input5.check 15 strip340Cell5 strip340Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨7, (24313320424601/60000000000000), (341/840), (-1/2), (-4279085469/10000000000), (1188704271/625000000), (898437500000000000000/4160464949213526865527), 3⟩],
   [⟨7, (24313320424601/60000000000000), (341/840), 0, (58225009/500000000), (1188704271/625000000), (664062500000000000000/1386821649737842288509), 4⟩],
   (23292720574803382500000000000000000/32766572869719675793486627901958511)⟩

theorem checked6 : input6.check 15 strip340Cell6 strip340Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip340Box1.domain 15)
  | 5 => some ⟨strip340Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip340Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip340Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip340
