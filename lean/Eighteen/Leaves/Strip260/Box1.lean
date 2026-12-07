module

public import Eighteen.CountPlacement.Strip260

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip260

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨6, (13/42), (521/1680), (-13/16), (-1966180217/2500000000), (1962400069/1000000000), (-53125000000000000000/264169240021341738153), 2⟩],
   [⟨6, (13/42), (521/1680), (-3/4), (-1803303787/2500000000), (1962400069/1000000000), (-193750000000000000000/1144733373425814198663), 2⟩],
   (-199729372199394260798211365561726349831/335266675879657364050000000000000000000)⟩

theorem checked5 : input5.check 18 strip260Cell5 strip260Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨6, (521/1680), (87/280), (-13/16), (-3934578531/5000000000), (19634348807/10000000000), (-5675000000000000000000/27488088328587049452807), 2⟩],
   [⟨6, (521/1680), (87/280), (-3/4), (-3609707893/5000000000), (19634348807/10000000000), (-1600000000000000000000/9162696109529016484269), 2⟩],
   (-711277844476195567101833874211387178907/1157167746693404390483750000000000000000)⟩

theorem checked6 : input6.check 18 strip260Cell6 strip260Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨6, (13/42), (87/280), (-3/4), (-916435011/1250000000), (19634348807/10000000000), (-1600000000000000000000/9162696109529016484269), 2⟩],
   [⟨6, (13/42), (87/280), (-1/2), (-4699697187/10000000000), (19634348807/10000000000), (-1300000000000000000000/27488088328587049452807), 2⟩],
   (-76479152400000000/577971599056587541)⟩

theorem checked7 : input7.check 18 strip260Cell7 strip260Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (13/42), (87/280), (-1/2), (-4699697187/10000000000), (19634348807/10000000000), (-1300000000000000000000/27488088328587049452807), 2⟩],
   [⟨6, (13/42), (87/280), 0, (283743877/5000000000), (19634348807/10000000000), (29687500000000000000/143167126742360549059), 3⟩],
   (45905098582975947189/145238410986500000000)⟩

theorem checked8 : input8.check 18 strip260Cell8 strip260Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip260Box1.domain 18)
  | 5 => some ⟨strip260Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip260Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip260Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip260Cell8, input8.certify checked8⟩
  | _ => none

theorem covers1 : strip260Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip260
