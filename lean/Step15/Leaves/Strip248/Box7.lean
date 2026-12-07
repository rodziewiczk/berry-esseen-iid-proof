module

public import Step15.CountPlacement.Strip248

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip248

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input48 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨5, (31/105), (83/280), (-1/2), (-4341650023/10000000000), (17687227319/10000000000), (39062500000000000000/1289693658826540639077), 2⟩],
   [⟨5, (31/105), (83/280), (-1/4), (-1588830803/10000000000), (17687227319/10000000000), (664062500000000000000/3869080976479621917231), 2⟩],
   (1767223828125/2616018614378)⟩

theorem checked48 : input48.check 15 strip248Cell48 strip248Box7.domain := by decide +kernel

def input49 : CountLeafInput :=
  ⟨(45/64),
   [],
   [⟨5, (31/105), (83/280), (-1/4), (-1588830803/10000000000), (17687227319/10000000000), (664062500000000000000/3869080976479621917231), 2⟩],
   [⟨5, (31/105), (83/280), 0, (136824267/1250000000), (17687227319/10000000000), (1210937500000000000000/3869080976479621917231), 3⟩],
   (1570865625000/1308009307189)⟩

theorem checked49 : input49.check 15 strip248Cell49 strip248Box7.domain := by decide +kernel

def input50 : CountLeafInput :=
  ⟨(45/64),
   [],
   [⟨5, (31/105), (83/280), 0, (136824267/1250000000), (17687227319/10000000000), (1210937500000000000000/3869080976479621917231), 3⟩],
   [⟨5, (31/105), (83/280), (1/2), (6060688729/10000000000), (17687227319/10000000000), (2304687500000000000000/3869080976479621917231), 4⟩],
   (52346075665843328607/33485038264038400000)⟩

theorem checked50 : input50.check 15 strip248Cell50 strip248Box7.domain := by decide +kernel

def lookup7 : ℕ → Option (CertifiedRectangle strip248Box7.domain 15)
  | 48 => some ⟨strip248Cell48, input48.certify checked48⟩
  | 49 => some ⟨strip248Cell49, input49.certify checked49⟩
  | 50 => some ⟨strip248Cell50, input50.certify checked50⟩
  | _ => none

theorem covers7 : strip248Box7.checkLeaves lookup7 := by decide +kernel

end Sharp.Step15.Leaves.Strip248
