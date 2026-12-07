module

public import Step16.CountPlacement.Strip249

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip249

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input17 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (83/280), (25/84), (-5/8), (-1493763437/2500000000), (18288442257/10000000000), (-5078125000/24003580461), 2⟩],
   [⟨5, (83/280), (25/84), (-1/2), (-4691376087/10000000000), (18288442257/10000000000), (-3437500000/24003580461), 2⟩],
   (-5155478150491443736006219604526072921/11469767368499797577187500000000000000)⟩

theorem checked17 : input17.check 16 strip249Cell17 strip249Box1.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (83/280), (25/84), (-1/2), (-4691376087/10000000000), (18288442257/10000000000), (-3437500000/24003580461), 2⟩],
   [⟨5, (83/280), (25/84), (-3/8), (-3395076859/10000000000), (18288442257/10000000000), (-1796875000/24003580461), 2⟩],
   (-671103679900500000000/3046370213073546236501)⟩

theorem checked18 : input18.check 16 strip249Cell18 strip249Box1.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (83/280), (25/84), (-3/8), (-3395076859/10000000000), (18288442257/10000000000), (-1796875000/24003580461), 2⟩],
   [⟨5, (83/280), (25/84), (-5/16), (-343007077/1250000000), (18288442257/10000000000), (-976562500/24003580461), 2⟩],
   (-317594348431828125000/3046370213073546236501)⟩

theorem checked19 : input19.check 16 strip249Cell19 strip249Box1.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (83/280), (25/84), (-5/16), (-343007077/1250000000), (18288442257/10000000000), (-976562500/24003580461), 2⟩],
   [⟨5, (83/280), (25/84), (-1/4), (-2092130681/10000000000), (18288442257/10000000000), (-156250000/24003580461), 2⟩],
   (19947500000/1333430606751)⟩

theorem checked20 : input20.check 16 strip249Cell20 strip249Box1.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (83/280), (25/84), (-1/4), (-2092130681/10000000000), (18288442257/10000000000), (-156250000/24003580461), 2⟩],
   [⟨5, (83/280), (25/84), 0, (508706331/10000000000), (18288442257/10000000000), (10000000000000000000000/76811457492019202864373), 2⟩],
   (38269260180241909/107102859980000000)⟩

theorem checked21 : input21.check 16 strip249Cell21 strip249Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip249Box1.domain 16)
  | 17 => some ⟨strip249Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip249Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip249Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip249Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip249Cell21, input21.certify checked21⟩
  | _ => none

theorem covers1 : strip249Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip249
