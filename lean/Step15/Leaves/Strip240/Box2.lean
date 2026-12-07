module

public import Step15.CountPlacement.Strip240

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip240

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (2/7), (241/840), (-1/2), (-2305374011/5000000000), (17518151423/10000000000), (-56250000000000000000000/122627059938179748574903), 3⟩],
   [⟨4, (2/7), (241/840), 0, (2559881/125000000), (17518151423/10000000000), (-21250000000000000000000/122627059938179748574903), 2⟩],
   (-1919671252540003209604309794825250617/3447702351530666429687500000000000000)⟩

theorem checked5 : input5.check 15 strip240Cell5 strip240Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (2/7), (241/840), 0, (2559881/125000000), (17518151423/10000000000), (-21250000000000000000000/122627059938179748574903), 2⟩],
   [⟨4, (2/7), (241/840), (1/4), (1362071123/5000000000), (17518151423/10000000000), (-3750000000000000000000/122627059938179748574903), 2⟩],
   (-30943640847656250/441305900995925303)⟩

theorem checked6 : input6.check 15 strip240Cell6 strip240Box2.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨4, (2/7), (241/840), (1/4), (1362071123/5000000000), (17518151423/10000000000), (-3750000000000000000000/122627059938179748574903), 2⟩],
   [⟨4, (2/7), (241/840), (1/2), (2627247031/5000000000), (17518151423/10000000000), (26855468750000000000/239505976494770105799), 2⟩],
   (172942090966671299/447281140000000000)⟩

theorem checked7 : input7.check 15 strip240Cell7 strip240Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip240Box2.domain 15)
  | 5 => some ⟨strip240Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip240Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip240Cell7, input7.certify checked7⟩
  | _ => none

theorem covers2 : strip240Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip240
