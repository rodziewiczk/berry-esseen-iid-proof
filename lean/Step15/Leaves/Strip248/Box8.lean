module

public import Step15.CountPlacement.Strip248

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip248

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input51 : CountLeafInput :=
  ⟨(45/64),
   [(7/4)],
   [⟨5, (31/105), (83/280), (-1/2), (-4341650023/10000000000), (17687227319/10000000000), (39062500000000000000/1289693658826540639077), 2⟩],
   [⟨5, (31/105), (83/280), 0, (136824267/1250000000), (17687227319/10000000000), (1210937500000000000000/3869080976479621917231), 3⟩],
   (1570865625000/1308009307189)⟩

theorem checked51 : input51.check 15 strip248Cell51 strip248Box8.domain := by decide +kernel

def input52 : CountLeafInput :=
  ⟨(45/64),
   [],
   [⟨5, (31/105), (83/280), 0, (136824267/1250000000), (17687227319/10000000000), (1210937500000000000000/3869080976479621917231), 3⟩],
   [⟨5, (31/105), (83/280), (1/2), (6060688729/10000000000), (17687227319/10000000000), (2304687500000000000000/3869080976479621917231), 4⟩],
   (16409001946772831697/11312512927040000000)⟩

theorem checked52 : input52.check 15 strip248Cell52 strip248Box8.domain := by decide +kernel

def lookup8 : ℕ → Option (CertifiedRectangle strip248Box8.domain 15)
  | 51 => some ⟨strip248Cell51, input51.certify checked51⟩
  | 52 => some ⟨strip248Cell52, input52.certify checked52⟩
  | _ => none

theorem covers8 : strip248Box8.checkLeaves lookup8 := by decide +kernel

end Sharp.Step15.Leaves.Strip248
