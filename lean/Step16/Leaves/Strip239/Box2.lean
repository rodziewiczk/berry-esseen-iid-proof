module

public import Step16.CountPlacement.Strip239

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip239

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (239/840), (2/7), 0, (121329893/5000000000), (18070158059/10000000000), (-5000000000/15811388299), 2⟩],
   [⟨4, (239/840), (2/7), (1/4), (109403209/400000000), (18070158059/10000000000), (-2812500000/15811388299), 2⟩],
   (-259718534826221946643208254558844212951/433808134963250879892500000000000000000)⟩

theorem checked10 : input10.check 16 strip239Cell10 strip239Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(31/32),
   [0],
   [⟨4, (239/840), (2/7), (1/4), (109403209/400000000), (18070158059/10000000000), (-2812500000/15811388299), 2⟩],
   [⟨4, (239/840), (2/7), (1/2), (5289498333/10000000000), (18070158059/10000000000), (-625000000/15811388299), 2⟩],
   (-1644839801281250000/15774841271390941087)⟩

theorem checked11 : input11.check 16 strip239Cell11 strip239Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(47/64),
   [(7/4)],
   [⟨5, (239/840), (2/7), (-1/2), (-4457830373/10000000000), (18070158059/10000000000), (-625000000/15811388299), 2⟩],
   [⟨5, (239/840), (2/7), 0, (442800489/5000000000), (18070158059/10000000000), (2000000000000000000000/8432740428002108185107), 3⟩],
   (69250180010353197471/202525305037703125000)⟩

theorem checked12 : input12.check 16 strip239Cell12 strip239Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip239Box2.domain 16)
  | 10 => some ⟨strip239Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip239Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip239Cell12, input12.certify checked12⟩
  | _ => none

theorem covers2 : strip239Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip239
