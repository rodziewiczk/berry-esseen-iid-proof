module

public import Step16.CountPlacement.Strip242

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip242

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (121/420), (81/280), (-1/2), (-2176964501/5000000000), (9068615987/5000000000), (-19750000000/31740155951), 3⟩],
   [⟨4, (121/420), (81/280), 0, (253926843/10000000000), (9068615987/5000000000), (-11000000000/31740155951), 3⟩],
   (-15748932898840737231101419310971873/14534878426500153182373046875000000)⟩

theorem checked5 : input5.check 16 strip242Cell5 strip242Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (121/420), (81/280), 0, (253926843/10000000000), (9068615987/5000000000), (-11000000000/31740155951), 3⟩],
   [⟨4, (121/420), (81/280), (1/8), (1486296093/10000000000), (9068615987/5000000000), (-8812500000/31740155951), 2⟩],
   (-10645966562000000000/11906972406988925487)⟩

theorem checked6 : input6.check 16 strip242Cell6 strip242Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (121/420), (97/336), (1/8), (496061/3125000), (4531537103/2500000000), (-12968750000/47581139571), 2⟩],
   [⟨4, (121/420), (97/336), (5/32), (1900034513/10000000000), (4531537103/2500000000), (-12148437500/47581139571), 2⟩],
   (-4444509078976542187500/5177703166312439232041)⟩

theorem checked7 : input7.check 16 strip242Cell7 strip242Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (121/420), (323/1120), (5/32), (1950990343/10000000000), (18120592357/10000000000), (-2671875000/10570345541), 2⟩],
   [⟨4, (121/420), (323/1120), (3/16), (2265301923/10000000000), (18120592357/10000000000), (-7468750000/31711036623), 2⟩],
   (-4622827508769681640625/5748009571431707595444)⟩

theorem checked8 : input8.check 16 strip242Cell8 strip242Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (323/1120), (97/336), (5/32), (975960943/5000000000), (4531537103/2500000000), (-12148437500/47581139571), 2⟩],
   [⟨4, (323/1120), (97/336), (3/16), (1133109623/5000000000), (4531537103/2500000000), (-11328125000/47581139571), 2⟩],
   (-29918275490363662500000/36841850349843211364149)⟩

theorem checked9 : input9.check 16 strip242Cell9 strip242Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (97/336), (81/280), (1/8), (794706343/5000000000), (9068615987/5000000000), (-8812500000/31740155951), 2⟩],
   [⟨4, (97/336), (81/280), (5/32), (1901993897/10000000000), (9068615987/5000000000), (-8265625000/31740155951), 2⟩],
   (-806552770009787500000/923208499368643008579)⟩

theorem checked10 : input10.check 16 strip242Cell10 strip242Box1.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (97/336), (971/3360), (5/32), (1952908313/10000000000), (4532923737/2500000000), (-3068359375/11898924807), 2⟩],
   [⟨4, (97/336), (971/3360), (3/16), (1133595851/5000000000), (4532923737/2500000000), (-2863281250/11898924807), 2⟩],
   (-3403144691281863281250/4150846248210752376751)⟩

theorem checked11 : input11.check 16 strip242Cell11 strip242Box1.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (971/3360), (81/280), (5/32), (976974773/5000000000), (9068615987/5000000000), (-8265625000/31740155951), 2⟩],
   [⟨4, (971/3360), (81/280), (3/16), (2268219231/10000000000), (9068615987/5000000000), (-7718750000/31740155951), 2⟩],
   (-76454466608135656250000/92377358277484760005947)⟩

theorem checked12 : input12.check 16 strip242Cell12 strip242Box1.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (121/420), (97/336), (-13/16), (-482523707/625000000), (4531537103/2500000000), (-11328125000/47581139571), 2⟩],
   [⟨5, (121/420), (97/336), (-25/32), (-1848932901/2500000000), (4531537103/2500000000), (-10507812500/47581139571), 2⟩],
   (-297442548398633203125/398284858947110710157)⟩

theorem checked13 : input13.check 16 strip242Cell13 strip242Box1.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (121/420), (97/336), (-25/32), (-1848932901/2500000000), (4531537103/2500000000), (-10507812500/47581139571), 2⟩],
   [⟨5, (121/420), (97/336), (-3/4), (-883730691/1250000000), (4531537103/2500000000), (-9687500000/47581139571), 2⟩],
   (-3572032913979124218750/5177703166312439232041)⟩

theorem checked14 : input14.check 16 strip242Cell14 strip242Box1.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (97/336), (81/280), (-13/16), (-1545000517/2000000000), (9068615987/5000000000), (-7718750000/31740155951), 2⟩],
   [⟨5, (97/336), (81/280), (-25/32), (-57822657/78125000), (9068615987/5000000000), (-7171875000/31740155951), 2⟩],
   (-704148874063665625000/923208499368643008579)⟩

theorem checked15 : input15.check 16 strip242Cell15 strip242Box1.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (97/336), (81/280), (-25/32), (-57822657/78125000), (9068615987/5000000000), (-7171875000/31740155951), 2⟩],
   [⟨5, (97/336), (81/280), (-3/4), (-3538167477/5000000000), (9068615987/5000000000), (-125000000/598870867), 2⟩],
   (-651885214445893750000/923208499368643008579)⟩

theorem checked16 : input16.check 16 strip242Cell16 strip242Box1.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (121/420), (81/280), (-3/4), (-897039933/1250000000), (9068615987/5000000000), (-125000000/598870867), 2⟩],
   [⟨5, (121/420), (81/280), (-1/2), (-141856829/312500000), (9068615987/5000000000), (-2250000000/31740155951), 2⟩],
   (-11814902028208402983176541/17463559530250424047600000)⟩

theorem checked17 : input17.check 16 strip242Cell17 strip242Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip242Box1.domain 16)
  | 5 => some ⟨strip242Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip242Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip242Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip242Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip242Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip242Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip242Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip242Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip242Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip242Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip242Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip242Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip242Cell17, input17.certify checked17⟩
  | _ => none

theorem covers1 : strip242Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip242
