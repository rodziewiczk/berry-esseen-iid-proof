module

public import Step15.CountPlacement.Strip266

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip266

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input28 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (19/60), (89/280), (-1/4), (-2186101957/10000000000), (4508574951/2500000000), (-625000000000000000000/63120049303687742262757), 2⟩],
   [⟨5, (19/60), (89/280), 0, (411983881/10000000000), (4508574951/2500000000), (39062500000000000000/303461775563747507217), 2⟩],
   (74803125000/150988438727)⟩

theorem checked28 : input28.check 15 strip266Cell28 strip266Box3.domain := by decide +kernel

def input29 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (19/60), (89/280), 0, (411983881/10000000000), (4508574951/2500000000), (39062500000000000000/303461775563747507217), 2⟩],
   [⟨5, (19/60), (89/280), (1/4), (2961349607/10000000000), (4508574951/2500000000), (117187500000000000000/438333675814301954869), 3⟩],
   (149606250000/150988438727)⟩

theorem checked29 : input29.check 15 strip266Cell29 strip266Box3.domain := by decide +kernel

def input30 : CountLeafInput :=
  ⟨(25/32),
   [0],
   [⟨5, (19/60), (89/280), (1/4), (2961349607/10000000000), (4508574951/2500000000), (117187500000000000000/438333675814301954869), 3⟩],
   [⟨5, (19/60), (89/280), (1/2), (1354527089/2500000000), (4508574951/2500000000), (1601562500000000000000/3945003082328717593821), 3⟩],
   (21834194703609189/15098843872700000)⟩

theorem checked30 : input30.check 15 strip266Cell30 strip266Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip266Box3.domain 15)
  | 28 => some ⟨strip266Cell28, input28.certify checked28⟩
  | 29 => some ⟨strip266Cell29, input29.certify checked29⟩
  | 30 => some ⟨strip266Cell30, input30.certify checked30⟩
  | _ => none

theorem covers3 : strip266Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip266
