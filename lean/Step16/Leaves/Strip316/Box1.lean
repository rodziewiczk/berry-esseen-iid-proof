module

public import Step16.CountPlacement.Strip316

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip316

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (79/210), (211/560), 0, 0, (9691609563/5000000000), (-500000000/33920633467), 2⟩, ⟨6, (211/560), (317/840), 0, 0, (1938925761/1000000000), (-1000000000/50896801221), 2⟩],
   [⟨6, (79/210), (317/840), (1/2), (2487218649/5000000000), (1938925761/1000000000), (97000000000000000000000/407174409852101793602463), 3⟩],
   (665695454521824783/793252057820000000)⟩

theorem checked3 : input3.check 16 strip316Cell3 strip316Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨7, (188179321759237/500000000000000), (317/840), (-1/2), (-4198652373/10000000000), (1938925761/1000000000), (97000000000000000000000/407174409852101793602463), 3⟩],
   [⟨7, (188179321759237/500000000000000), (317/840), 0, (322670783/2500000000), (1938925761/1000000000), (202000000000000000000000/407174409852101793602463), 4⟩],
   (3726611458845249281250000000000000000/4441863800271539681742832482480697531)⟩

theorem checked4 : input4.check 16 strip316Cell4 strip316Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip316Box1.domain 16)
  | 3 => some ⟨strip316Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip316Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip316Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip316
