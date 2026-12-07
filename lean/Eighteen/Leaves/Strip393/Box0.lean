module

public import Eighteen.CountPlacement.Strip393

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip393

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨8, (131/280), (1573/3360), 0, 0, (21170134281/10000000000), (-14937500000000000000000/74095469970007474960083), 2⟩, ⟨8, (1573/3360), (787/1680), 0, 0, (423418727/200000000), (-1890625000000000000000/9262284652410515553051), 2⟩, ⟨8, (787/1680), (15/32), 0, 0, (10585865429/5000000000), (-4375000000000000000000/21171730854960447406461), 2⟩, ⟨8, (15/32), (197/420), 0, 0, (10586258903/5000000000), (-484375000000000000000/2315744134502782558113), 2⟩],
   [⟨8, (131/280), (197/420), (1/2), (4980553297/10000000000), (10586258903/5000000000), (10000000000000000000/370519061594778753503), 2⟩],
   (1228766000000/9739312806073)⟩

theorem checked0 : input0.check 18 strip393Cell0 strip393Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨9, (131/280), (197/420), (-1/2), (-4901586281/10000000000), (10586258903/5000000000), (10000000000000000000/370519061594778753503), 2⟩],
   [⟨9, (131/280), (197/420), 0, (60617653/2000000000), (10586258903/5000000000), (97500000000000000000/370519061594778753503), 3⟩],
   (2914850366895216617/6087070503795625000)⟩

theorem checked1 : input1.check 18 strip393Cell1 strip393Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip393Box0.domain 18)
  | 0 => some ⟨strip393Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip393Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip393Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip393
