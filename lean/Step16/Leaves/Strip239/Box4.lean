module

public import Step16.CountPlacement.Strip239

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip239

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input30 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨5, (239/840), (479/1680), (-5/16), (-36328927/156250000), (18058844983/10000000000), (13187500000000000000000/189617872332047404468083), 2⟩],
   [⟨5, (239/840), (479/1680), (-1/4), (-1653594889/10000000000), (18058844983/10000000000), (19750000000000000000000/189617872332047404468083), 2⟩],
   (5562958800000/12961619522413)⟩

theorem checked30 : input30.check 16 strip239Cell30 strip239Box4.domain := by decide +kernel

def input31 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨5, (479/1680), (2/7), (-5/16), (-292928603/1250000000), (18070158059/10000000000), (1625000000000000000000/25298221284006324555321), 2⟩],
   [⟨5, (479/1680), (2/7), (-1/4), (-836480039/5000000000), (18070158059/10000000000), (2500000000000000000000/25298221284006324555321), 2⟩],
   (211794576000000/519443714062471)⟩

theorem checked31 : input31.check 16 strip239Cell31 strip239Box4.domain := by decide +kernel

def input32 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (239/840), (2/7), (-1/4), (-1766738189/10000000000), (18070158059/10000000000), (2500000000000000000000/25298221284006324555321), 2⟩],
   [⟨5, (239/840), (2/7), 0, (442800489/5000000000), (18070158059/10000000000), (2000000000000000000000/8432740428002108185107), 3⟩],
   (12600436800000/12961619522413)⟩

theorem checked32 : input32.check 16 strip239Cell32 strip239Box4.domain := by decide +kernel

def input33 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (239/840), (2/7), 0, (442800489/5000000000), (18070158059/10000000000), (2000000000000000000000/8432740428002108185107), 3⟩],
   [⟨5, (239/840), (2/7), (1/2), (588104533/1000000000), (18070158059/10000000000), (13000000000000000000000/25298221284006324555321), 4⟩],
   (612924759816345523953/405050610075406250000)⟩

theorem checked33 : input33.check 16 strip239Cell33 strip239Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip239Box4.domain 16)
  | 30 => some ⟨strip239Cell30, input30.certify checked30⟩
  | 31 => some ⟨strip239Cell31, input31.certify checked31⟩
  | 32 => some ⟨strip239Cell32, input32.certify checked32⟩
  | 33 => some ⟨strip239Cell33, input33.certify checked33⟩
  | _ => none

theorem covers4 : strip239Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step16.Leaves.Strip239
