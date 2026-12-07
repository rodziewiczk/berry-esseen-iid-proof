module

public import Step15.CountPlacement.Strip248

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip248

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input20 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (31/105), (83/280), 0, (158627031/10000000000), (17687227319/10000000000), (-3906250000000000000000/15476323902525631271343), 2⟩],
   [⟨4, (31/105), (83/280), (1/4), (106677339/400000000), (17687227319/10000000000), (-1718750000000000000000/15476323902525631271343), 2⟩],
   (-15041706900893223473350010381487521931/43962091893188653387520000000000000000)⟩

theorem checked20 : input20.check 15 strip248Cell20 strip248Box3.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(15/16),
   [0],
   [⟨4, (31/105), (83/280), (1/4), (106677339/400000000), (17687227319/10000000000), (-1718750000000000000000/15476323902525631271343), 2⟩],
   [⟨4, (31/105), (83/280), (1/2), (5214857681/10000000000), (17687227319/10000000000), (39062500000000000000/1289693658826540639077), 2⟩],
   (196358203125/1308009307189)⟩

theorem checked21 : input21.check 15 strip248Cell21 strip248Box3.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨5, (31/105), (83/280), (-1/2), (-4341650023/10000000000), (17687227319/10000000000), (39062500000000000000/1289693658826540639077), 2⟩],
   [⟨5, (31/105), (83/280), 0, (136824267/1250000000), (17687227319/10000000000), (1210937500000000000000/3869080976479621917231), 3⟩],
   (128493066903908940513/334850382640384000000)⟩

theorem checked22 : input22.check 15 strip248Cell22 strip248Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip248Box3.domain 15)
  | 20 => some ⟨strip248Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip248Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip248Cell22, input22.certify checked22⟩
  | _ => none

theorem covers3 : strip248Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip248
