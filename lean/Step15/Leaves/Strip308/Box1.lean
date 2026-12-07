module

public import Step15.CountPlacement.Strip308

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip308

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (11/30), (42986068519511/117187500000000), 0, (81794997/10000000000), (3733054591/2000000000), (-5022167704974080000000/18665272951865857557871), 2⟩],
   [⟨5, (11/30), (42986068519511/117187500000000), (1/8), (1339045739/10000000000), (3733054591/2000000000), (-3772167704974080000000/18665272951865857557871), 2⟩],
   (-1051539337608131136352476180385082812500/1700600099752903589711866596885926820193)⟩

theorem checked2 : input2.check 15 strip308Cell2 strip308Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(63/64),
   [(-1/4), (5411/4096)],
   [⟨5, (11/30), (103/280), (1/8), (1173792207/10000000000), (9338193053/5000000000), (-6875000000000000000000/32683675678322224434011), 2⟩],
   [⟨5, (11/30), (103/280), (1/4), (1222795789/5000000000), (9338193053/5000000000), (-4687500000000000000000/32683675678322224434011), 2⟩],
   (-407114489227049289333501889097237/989307012906137578125000000000000)⟩

theorem checked3 : input3.check 15 strip308Cell3 strip308Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(63/64),
   [0],
   [⟨5, (11/30), (103/280), (1/4), (1222795789/5000000000), (9338193053/5000000000), (-4687500000000000000000/32683675678322224434011), 2⟩],
   [⟨5, (11/30), (103/280), (1/2), (5020302901/10000000000), (9338193053/5000000000), (-312500000000000000000/32683675678322224434011), 2⟩],
   0⟩

theorem checked4 : input4.check 15 strip308Cell4 strip308Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨6, (11/30), (103/280), (-1/2), (-4797140629/10000000000), (9338193053/5000000000), (-312500000000000000000/32683675678322224434011), 2⟩],
   [⟨6, (11/30), (103/280), 0, (125268893/2500000000), (9338193053/5000000000), (117187500000000000000/453939940070949780259), 3⟩],
   (222932039803039071/629474572801250000)⟩

theorem checked5 : input5.check 15 strip308Cell5 strip308Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip308Box1.domain 15)
  | 2 => some ⟨strip308Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip308Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip308Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip308Cell5, input5.certify checked5⟩
  | _ => none

theorem covers1 : strip308Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip308
