module

public import Step16.CountPlacement.Strip295

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip295

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨6, (59/168), (22487537071377/64000000000000), (-13/16), (-7942226947/10000000000), (19095903613/10000000000), (-1737537071377/7638361444800), 2⟩],
   [⟨6, (59/168), (22487537071377/64000000000000), (-3/4), (-729924169/1000000000), (19095903613/10000000000), (-495845690459/2546120481600), 2⟩],
   (-1221668779361254052321095719256332800000/1976270696644834582462655240149694071437)⟩

theorem checked2 : input2.check 16 strip295Cell2 strip295Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨6, (59/168), (37/105), (-3/4), (-7474156491/10000000000), (2388559277/1250000000), (-20375000000/100319489613), 2⟩],
   [⟨6, (59/168), (37/105), (-1/2), (-487249271/1000000000), (2388559277/1250000000), (-7250000000/100319489613), 2⟩],
   (-9236407102025610274605058361313/46406136950456942600000000000000)⟩

theorem checked3 : input3.check 16 strip295Cell3 strip295Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨6, (59/168), (37/105), (-1/2), (-487249271/1000000000), (2388559277/1250000000), (-7250000000/100319489613), 2⟩],
   [⟨6, (59/168), (37/105), (-1/4), (-2246148649/10000000000), (2388559277/1250000000), (11750000000000000000000/200638979268050159744817), 2⟩],
   (460787250000/1918617935363)⟩

theorem checked4 : input4.check 16 strip295Cell4 strip295Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (59/168), (37/105), (-1/4), (-2246148649/10000000000), (2388559277/1250000000), (11750000000000000000000/200638979268050159744817), 2⟩],
   [⟨6, (59/168), (37/105), 0, (359480233/10000000000), (2388559277/1250000000), (38000000000000000000000/200638979268050159744817), 2⟩],
   (63577002996534114171/191861793536300000000)⟩

theorem checked5 : input5.check 16 strip295Cell5 strip295Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip295Box1.domain 16)
  | 2 => some ⟨strip295Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip295Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip295Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip295Cell5, input5.certify checked5⟩
  | _ => none

theorem covers1 : strip295Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip295
