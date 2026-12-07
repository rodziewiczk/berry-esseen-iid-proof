module

public import Step16.CountPlacement.Strip275

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip275

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input47 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (55/168), (23/70), 0, (4128449/10000000000), (2348468889/1250000000), (-4500000000/32878564439), 2⟩],
   [⟨5, (55/168), (23/70), (1/2), (5059016983/10000000000), (2348468889/1250000000), (8500000000000000000000/65757128892016439282223), 2⟩],
   (33511800000/66282631367)⟩

theorem checked47 : input47.check 16 strip275Cell47 strip275Box2.domain := by decide +kernel

def input48 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨6, (55/168), (23/70), (-1/2), (-173222247/400000000), (2348468889/1250000000), (8500000000000000000000/65757128892016439282223), 2⟩],
   [⟨6, (55/168), (23/70), 0, (569584687/5000000000), (2348468889/1250000000), (2000000000000000000000/5058240684001264560171), 3⟩],
   (396248092225669529433/364554472518500000000)⟩

theorem checked48 : input48.check 16 strip275Cell48 strip275Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip275Box2.domain 16)
  | 47 => some ⟨strip275Cell47, input47.certify checked47⟩
  | 48 => some ⟨strip275Cell48, input48.certify checked48⟩
  | _ => none

theorem covers2 : strip275Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip275
