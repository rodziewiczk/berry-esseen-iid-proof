module

public import Step15.CountPlacement.Strip297

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip297

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input16 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (99/280), (2653366072858693/7500000000000000), 0, (40196807/5000000000), (18518382961/10000000000), (-798781629472359375/4822495562313146741), 2⟩],
   [⟨5, (99/280), (2653366072858693/7500000000000000), (1/2), (5157429961/10000000000), (18518382961/10000000000), (60396204463316875000/578699467598757758049), 2⟩],
   (2792650000000/7787892312531)⟩

theorem checked16 : input16.check 15 strip297Cell16 strip297Box3.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨6, (99/280), (149/420), (-1/2), (-2258790989/5000000000), (1852994451/1000000000), (3906250000000000000/40534253619371527113), 2⟩],
   [⟨6, (99/280), (149/420), 0, (450798791/5000000000), (1852994451/1000000000), (14843750000000000000/40534253619371527113), 3⟩],
   (13790980719464469857/14277802572973500000)⟩

theorem checked17 : input17.check 15 strip297Cell17 strip297Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip297Box3.domain 15)
  | 16 => some ⟨strip297Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip297Cell17, input17.certify checked17⟩
  | _ => none

theorem covers3 : strip297Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip297
