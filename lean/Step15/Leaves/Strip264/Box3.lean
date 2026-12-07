module

public import Step15.CountPlacement.Strip264

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip264

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input32 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (11/35), (53/168), (-1/4), (-2136206731/10000000000), (8998978353/5000000000), (976562500000000000/98426325752755279713), 2⟩],
   [⟨5, (11/35), (53/168), 0, (471036371/10000000000), (8998978353/5000000000), (4882812500000000000/32808775250918426571), 2⟩],
   (87270312500/153196152747)⟩

theorem checked32 : input32.check 15 strip264Cell32 strip264Box3.domain := by decide +kernel

def input33 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (11/35), (53/168), 0, (471036371/10000000000), (8998978353/5000000000), (4882812500000000000/32808775250918426571), 2⟩],
   [⟨5, (11/35), (53/168), (1/4), (1510912559/5000000000), (8998978353/5000000000), (28320312500000000000/98426325752755279713), 3⟩],
   (109087890625/102130768498)⟩

theorem checked33 : input33.check 15 strip264Cell33 strip264Box3.domain := by decide +kernel

def input34 : CountLeafInput :=
  ⟨(25/32),
   [(1/8)],
   [⟨5, (11/35), (53/168), (1/4), (1510912559/5000000000), (8998978353/5000000000), (28320312500000000000/98426325752755279713), 3⟩],
   [⟨5, (11/35), (53/168), (1/2), (5472833819/10000000000), (8998978353/5000000000), (41992187500000000000/98426325752755279713), 3⟩],
   (19638224531847309661/13072738367744000000)⟩

theorem checked34 : input34.check 15 strip264Cell34 strip264Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip264Box3.domain 15)
  | 32 => some ⟨strip264Cell32, input32.certify checked32⟩
  | 33 => some ⟨strip264Cell33, input33.certify checked33⟩
  | 34 => some ⟨strip264Cell34, input34.certify checked34⟩
  | _ => none

theorem covers3 : strip264Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip264
