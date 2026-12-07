module

public import Eighteen.CountPlacement.Strip394

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip394

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨8, (197/420), (1577/3360), 0, 0, (10586648597/5000000000), (-3921875000000000000000/18526635042328948660083), 2⟩, ⟨8, (1577/3360), (263/560), 0, 0, (21174069023/10000000000), (-3175000000000000000000/14821848314638516371969), 2⟩, ⟨8, (263/560), (1579/3360), 0, 0, (4234966659/2000000000), (-32125000000000000000000/148223833061137291846143), 2⟩, ⟨8, (1579/3360), (79/168), 0, 0, (2117559001/1000000000), (-3250000000000000000000/14822913005318948885019), 2⟩],
   [⟨8, (197/420), (79/168), (1/2), (4991549471/10000000000), (2117559001/1000000000), (31250000000000000000/1852864126036536395013), 2⟩],
   (314173125000/3425526797891)⟩

theorem checked0 : input0.check 18 strip394Cell0 strip394Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨9, (197/420), (79/168), (-1/2), (-982940123/2000000000), (2117559001/1000000000), (31250000000000000000/1852864126036536395013), 2⟩],
   [⟨9, (197/420), (79/168), 0, (28253591/1000000000), (2117559001/1000000000), (156250000000000000000/617621375345512131671), 3⟩],
   (1039724037178108568433/2192337150650240000000)⟩

theorem checked1 : input1.check 18 strip394Cell1 strip394Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip394Box0.domain 18)
  | 0 => some ⟨strip394Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip394Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip394Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip394
