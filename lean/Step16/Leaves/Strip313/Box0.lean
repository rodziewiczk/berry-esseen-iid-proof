module

public import Step16.CountPlacement.Strip313

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip313

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨5, (313/840), (1492752622166827/4000000000000000), 0, (327752799/10000000000), (19346059283/10000000000), (-242752622166827/483651482000000), 3⟩],
   [⟨5, (313/840), (1492752622166827/4000000000000000), (1/4), (711407643/2500000000), (19346059283/10000000000), (-180252622166827/483651482000000), 3⟩],
   (-38995822968067457751040643452642259104000000/34933909305266142722856987154894856521288811)⟩

theorem checked0 : input0.check 16 strip313Cell0 strip313Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(71/64),
   [0],
   [⟨5, (313/840), (157/420), (1/4), (342475867/1250000000), (3870511811/2000000000), (-38375000000/101600935023), 3⟩],
   [⟨5, (313/840), (157/420), (1/2), (5376732661/10000000000), (3870511811/2000000000), (-25250000000/101600935023), 2⟩],
   (-24906299556632549573224223676745071633/34421708651190388341875000000000000000)⟩

theorem checked1 : input1.check 16 strip313Cell1 strip313Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (313/840), (157/420), (-1/2), (-5062088681/10000000000), (3870511811/2000000000), (-25250000000/101600935023), 2⟩],
   [⟨6, (313/840), (209/560), 0, 0, (19346333303/10000000000), (1000000000000000000000/67712166564016928041641), 2⟩, ⟨6, (209/560), (157/420), 0, 0, (3870511811/2000000000), (1000000000000000000000/101600935044025400233761), 2⟩],
   (26809440000000/398770614318079)⟩

theorem checked2 : input2.check 16 strip313Cell2 strip313Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (313/840), (209/560), 0, 0, (19346333303/10000000000), (1000000000000000000000/67712166564016928041641), 2⟩, ⟨6, (209/560), (157/420), 0, 0, (3870511811/2000000000), (1000000000000000000000/101600935044025400233761), 2⟩],
   [⟨6, (313/840), (157/420), (1/2), (5004488501/10000000000), (3870511811/2000000000), (27250000000000000000000/101600935044025400233761), 3⟩],
   (32504427954617026527/99692653579519750000)⟩

theorem checked3 : input3.check 16 strip313Cell3 strip313Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip313Box0.domain 16)
  | 0 => some ⟨strip313Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip313Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip313Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip313Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip313Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip313
