module

public import Eighteen.CountPlacement.Strip247

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip247

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [1],
   [⟨5, (247/840), (31/105), (-3/4), (-6977902443/10000000000), (19352793397/10000000000), (-18625000000000000000000/33867388439993637964071), 3⟩],
   [⟨5, (247/840), (31/105), (-1/2), (-4726616081/10000000000), (19352793397/10000000000), (-4750000000000000000000/11289129479997879321357), 3⟩],
   (-421857646145773790388515856024722007849/306388825633871934850000000000000000000)⟩

theorem checked0 : input0.check 18 strip247Cell0 strip247Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [1],
   [⟨5, (247/840), (31/105), (-1/2), (-4726616081/10000000000), (19352793397/10000000000), (-4750000000000000000000/11289129479997879321357), 3⟩],
   [⟨5, (247/840), (31/105), (-3/8), (-1775925499/5000000000), (19352793397/10000000000), (-12062500000000000000000/33867388439993637964071), 3⟩],
   (-378633976875000000/322514553298812563)⟩

theorem checked1 : input1.check 18 strip247Cell1 strip247Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (247/840), (31/105), (-3/8), (-1775925499/5000000000), (19352793397/10000000000), (-12062500000000000000000/33867388439993637964071), 3⟩],
   [⟨5, (247/840), (31/105), (-1/4), (-117487841/500000000), (19352793397/10000000000), (-9875000000000000000000/33867388439993637964071), 2⟩],
   (-316260645750000000/322514553298812563)⟩

theorem checked2 : input2.check 18 strip247Cell2 strip247Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (247/840), (31/105), (-1/4), (-117487841/500000000), (19352793397/10000000000), (-9875000000000000000000/33867388439993637964071), 2⟩],
   [⟨5, (247/840), (31/105), 0, (118002559/10000000000), (19352793397/10000000000), (-5500000000000000000000/33867388439993637964071), 2⟩],
   (-1501992053786056660947/2356837120260553345000)⟩

theorem checked3 : input3.check 18 strip247Cell3 strip247Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip247Box0.domain 18)
  | 0 => some ⟨strip247Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip247Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip247Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip247Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip247Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip247
