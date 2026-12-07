module

public import Step16.CountPlacement.Strip227

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip227

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input29 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (227/840), (19/70), (-5/8), (-5438759521/10000000000), (17787865619/10000000000), (150000000000000000000/8301003956002075250989), 2⟩],
   [⟨5, (227/840), (19/70), (-1/2), (-4016483611/10000000000), (17787865619/10000000000), (2200000000000000000000/24903011868006225752967), 2⟩],
   (49597464000000/123589110672101)⟩

theorem checked29 : input29.check 16 strip227Cell29 strip227Box6.domain := by decide +kernel

def input30 : CountLeafInput :=
  ⟨(11/16),
   [(3/2)],
   [⟨5, (227/840), (19/70), (-1/2), (-4016483611/10000000000), (17787865619/10000000000), (2200000000000000000000/24903011868006225752967), 2⟩],
   [⟨5, (227/840), (19/70), (-1/4), (-602595121/5000000000), (17787865619/10000000000), (1900000000000000000000/8301003956002075250989), 3⟩],
   (119972244000000/123589110672101)⟩

theorem checked30 : input30.check 16 strip227Cell30 strip227Box6.domain := by decide +kernel

def input31 : CountLeafInput :=
  ⟨(11/16),
   [],
   [⟨5, (227/840), (19/70), (-1/4), (-602595121/5000000000), (17787865619/10000000000), (1900000000000000000000/8301003956002075250989), 3⟩],
   [⟨5, (227/840), (19/70), 0, (1511164129/10000000000), (17787865619/10000000000), (9200000000000000000000/24903011868006225752967), 3⟩],
   (190347024000000/123589110672101)⟩

theorem checked31 : input31.check 16 strip227Cell31 strip227Box6.domain := by decide +kernel

def input32 : CountLeafInput :=
  ⟨(11/16),
   [],
   [⟨5, (227/840), (19/70), 0, (1511164129/10000000000), (17787865619/10000000000), (9200000000000000000000/24903011868006225752967), 3⟩],
   [⟨5, (227/840), (19/70), (1/2), (6482464371/10000000000), (17787865619/10000000000), (5400000000000000000000/8301003956002075250989), 4⟩],
   (302789228414114647611/193107985425157812500)⟩

theorem checked32 : input32.check 16 strip227Cell32 strip227Box6.domain := by decide +kernel

def lookup6 : ℕ → Option (CertifiedRectangle strip227Box6.domain 16)
  | 29 => some ⟨strip227Cell29, input29.certify checked29⟩
  | 30 => some ⟨strip227Cell30, input30.certify checked30⟩
  | 31 => some ⟨strip227Cell31, input31.certify checked31⟩
  | 32 => some ⟨strip227Cell32, input32.certify checked32⟩
  | _ => none

theorem covers6 : strip227Box6.checkLeaves lookup6 := by decide +kernel

end Sharp.Step16.Leaves.Strip227
