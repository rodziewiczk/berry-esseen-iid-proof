module

public import Step16.CountPlacement.Strip265

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip265

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(55/64),
   [(-3/8), (1163/1024)],
   [⟨5, (53/168), (19/60), 0, (25253321/2000000000), (372140953/200000000), (-62500000/1744410717), 2⟩],
   [⟨5, (53/168), (19/60), (1/2), (5166056241/10000000000), (372140953/200000000), (13000000000000000000000/55821142956013955285739), 3⟩],
   (5093793600000/5664756923141)⟩

theorem checked10 : input10.check 16 strip265Cell10 strip265Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨6, (53/168), (19/60), (-1/2), (-1942899823/5000000000), (372140953/200000000), (13000000000000000000000/55821142956013955285739), 3⟩],
   [⟨6, (53/168), (19/60), 0, (427581257/2500000000), (372140953/200000000), (28000000000000000000000/55821142956013955285739), 3⟩],
   (1045577384654006635389/885118269240781250000)⟩

theorem checked11 : input11.check 16 strip265Cell11 strip265Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip265Box2.domain 16)
  | 10 => some ⟨strip265Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip265Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip265Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip265
