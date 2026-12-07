module

public import Step15.CountPlacement.Strip260

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip260

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input19 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (13/42), (87/280), (-3/4), (-7282670229/10000000000), (17923626239/10000000000), (-5750000000000000000000/25093076733768328280471), 2⟩],
   [⟨5, (13/42), (87/280), (-5/8), (-299184743/500000000), (17923626239/10000000000), (-4000000000000000000000/25093076733768328280471), 2⟩],
   (-12479644529201942585244564320529/26001848831392255859375000000000)⟩

theorem checked19 : input19.check 15 strip260Cell19 strip260Box3.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (13/42), (87/280), (-5/8), (-299184743/500000000), (17923626239/10000000000), (-4000000000000000000000/25093076733768328280471), 2⟩],
   [⟨5, (13/42), (87/280), (-1/2), (-4670204041/10000000000), (17923626239/10000000000), (-2250000000000000000000/25093076733768328280471), 2⟩],
   (-8939778750000000/34613661164349371)⟩

theorem checked20 : input20.check 15 strip260Cell20 strip260Box3.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (13/42), (87/280), (-1/2), (-4670204041/10000000000), (17923626239/10000000000), (-2250000000000000000000/25093076733768328280471), 2⟩],
   [⟨5, (13/42), (87/280), (-1/4), (-253114119/1250000000), (17923626239/10000000000), (48828125000000000000/980198310124882186317), 2⟩],
   (62834625000/290476821973)⟩

theorem checked21 : input21.check 15 strip260Cell21 strip260Box3.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (13/42), (87/280), (-1/4), (-253114119/1250000000), (17923626239/10000000000), (48828125000000000000/980198310124882186317), 2⟩],
   [⟨5, (13/42), (87/280), 0, (300463/5000000), (17923626239/10000000000), (185546875000000000000/980198310124882186317), 2⟩],
   (214072101816403551/558609273025000000)⟩

theorem checked22 : input22.check 15 strip260Cell22 strip260Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip260Box3.domain 15)
  | 19 => some ⟨strip260Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip260Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip260Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip260Cell22, input22.certify checked22⟩
  | _ => none

theorem covers3 : strip260Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip260
