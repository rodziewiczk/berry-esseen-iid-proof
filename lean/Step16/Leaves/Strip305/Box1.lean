module

public import Step16.CountPlacement.Strip305

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip305

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (61/168), (2910222278251383/8000000000000000), (-1/2), (-2460741327/5000000000), (1202714399/625000000), (-160222278251383/962171519000000), 2⟩],
   [⟨6, (61/168), (2910222278251383/8000000000000000), 0, (203426609/10000000000), (1202714399/625000000), (448888608743085000000/4810857596001202714399), 2⟩],
   (3574592000000/10462606278737)⟩

theorem checked6 : input6.check 16 strip305Cell6 strip305Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (61/168), (51/140), 0, (115053173/10000000000), (19249171729/10000000000), (12000000000000000000000/134744202124033686050531), 2⟩],
   [⟨6, (61/168), (51/140), (1/2), (2558286419/5000000000), (19249171729/10000000000), (47000000000000000000000/134744202124033686050531), 3⟩],
   (288042414969718709937/326956446210531250000)⟩

theorem checked7 : input7.check 16 strip305Cell7 strip305Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip305Box1.domain 16)
  | 6 => some ⟨strip305Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip305Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip305Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip305
