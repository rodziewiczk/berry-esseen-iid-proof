module

public import Eighteen.CountPlacement.Strip355

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip355

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨7, (71/168), (203/480), 0, 0, (419191931/200000000), (-6125000000000000000000/20959596546549089110677), 2⟩, ⟨7, (203/480), (237/560), 0, 0, (2620195357/1250000000), (-21625000000000000000000/73365469987354521703209), 2⟩, ⟨7, (237/560), (1423/3360), 0, 0, (20963521373/10000000000), (-43625000000000000000000/146744649597156352184709), 2⟩, ⟨7, (1423/3360), (89/210), 0, 0, (20965472101/10000000000), (-11000000000000000000000/36689576173296387527403), 2⟩],
   [⟨7, (71/168), (89/210), (1/2), (1246064117/2500000000), (20965472101/10000000000), (-250000000000000000000/4076619574810709725267), 2⟩],
   (-1575755111319922671792422812482831975513/9325537838426908292787500000000000000000)⟩

theorem checked0 : input0.check 18 strip355Cell0 strip355Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨8, (71/168), (89/210), (-1/2), (-630956623/1250000000), (20965472101/10000000000), (-250000000000000000000/4076619574810709725267), 2⟩],
   [⟨8, (71/168), (89/210), 0, (120421987/10000000000), (20965472101/10000000000), (65000000000000000000/366895761807296565459), 2⟩],
   (921574500000/1417505005117)⟩

theorem checked1 : input1.check 18 strip355Cell1 strip355Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨8, (71/168), (89/210), 0, (120421987/10000000000), (20965472101/10000000000), (65000000000000000000/366895761807296565459), 2⟩],
   [⟨8, (71/168), (89/210), (1/2), (5066668513/10000000000), (20965472101/10000000000), (152500000000000000000/366895761807296565459), 3⟩],
   (231338680487013589833/354376251279250000000)⟩

theorem checked2 : input2.check 18 strip355Cell2 strip355Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip355Box0.domain 18)
  | 0 => some ⟨strip355Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip355Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip355Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip355Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip355
