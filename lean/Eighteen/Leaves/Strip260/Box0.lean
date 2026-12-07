module

public import Eighteen.CountPlacement.Strip260

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip260

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨5, (13/42), (87/280), (-1/2), (-575874513/1250000000), (19634348807/10000000000), (-1700000000000000000000/3054232036509672161423), 3⟩],
   [⟨5, (13/42), (87/280), 0, (45906527/5000000000), (19634348807/10000000000), (-8300000000000000000000/27488088328587049452807), 2⟩],
   (-107749555612126008683987332952941366251/109271727022722124900000000000000000000)⟩

theorem checked0 : input0.check 18 strip260Cell0 strip260Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨5, (13/42), (87/280), 0, (45906527/5000000000), (19634348807/10000000000), (-8300000000000000000000/27488088328587049452807), 2⟩],
   [⟨5, (13/42), (87/280), (1/8), (333086903/2500000000), (19634348807/10000000000), (-6550000000000000000000/27488088328587049452807), 2⟩],
   (-1766087316123046875/2185434540454442498)⟩

theorem checked1 : input1.check 18 strip260Cell1 strip260Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨5, (13/42), (521/1680), (1/8), (289035169/2000000000), (1962400069/1000000000), (-800000000000000000000/3434200120277442595989), 2⟩],
   [⟨5, (13/42), (521/1680), (3/16), (2073920537/10000000000), (1962400069/1000000000), (-53125000000000000000/264169240021341738153), 2⟩],
   (-1032208255181250000/1454743010256155659)⟩

theorem checked2 : input2.check 18 strip260Cell2 strip260Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨5, (521/1680), (87/280), (1/8), (1446696123/10000000000), (19634348807/10000000000), (-6550000000000000000000/27488088328587049452807), 2⟩],
   [⟨5, (521/1680), (87/280), (3/16), (2075380963/10000000000), (19634348807/10000000000), (-5675000000000000000000/27488088328587049452807), 2⟩],
   (-20867499364359375000/28691799092783191363)⟩

theorem checked3 : input3.check 18 strip260Cell3 strip260Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨6, (13/42), (87/280), (-13/16), (-798198727/1000000000), (19634348807/10000000000), (-5675000000000000000000/27488088328587049452807), 2⟩],
   [⟨6, (13/42), (87/280), (-3/4), (-916435011/1250000000), (19634348807/10000000000), (-1600000000000000000000/9162696109529016484269), 2⟩],
   (-1796575928630612332069609281/2797356211781686397440000000)⟩

theorem checked4 : input4.check 18 strip260Cell4 strip260Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip260Box0.domain 18)
  | 0 => some ⟨strip260Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip260Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip260Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip260Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip260Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip260Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip260
