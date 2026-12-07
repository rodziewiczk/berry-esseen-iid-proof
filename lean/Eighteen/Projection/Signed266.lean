module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3724 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9977929/10000000), (307251/156250), (3298017/1250000)⟩],
    .empty⟩

theorem checked3724 : row3724.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row3725 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5035557/5000000), (9587963/5000000), (26347397/10000000)⟩],
    .empty⟩

theorem checked3725 : row3725.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row3726 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2529669/2500000), (11649/6250), (2624313/1000000)⟩],
    .empty⟩

theorem checked3726 : row3726.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row3727 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5086513/5000000), (1812379/1000000), (5223747/2000000)⟩],
    .empty⟩

theorem checked3727 : row3727.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row3728 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10179537/10000000), (8789629/5000000), (648259/250000)⟩],
    .empty⟩

theorem checked3728 : row3728.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row3729 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1016803/1000000), (17035131/10000000), (25705323/10000000)⟩],
    .empty⟩

theorem checked3729 : row3729.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row3730 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2027373/2000000), (16490509/10000000), (12722037/5000000)⟩],
    .empty⟩

theorem checked3730 : row3730.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row3731 : ProjectionRecord :=
  ⟨.defect,
    [⟨(78787/78125), (15944681/10000000), (3143399/1250000)⟩],
    .empty⟩

theorem checked3731 : row3731.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row3732 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10015121/10000000), (15415031/10000000), (6204743/2500000)⟩],
    .empty⟩

theorem checked3732 : row3732.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row3733 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9925589/10000000), (2978203/2000000), (24458743/10000000)⟩],
    .empty⟩

theorem checked3733 : row3733.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row3734 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9794763/10000000), (573877/400000), (24050513/10000000)⟩],
    .empty⟩

theorem checked3734 : row3734.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row3735 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2417623/2500000), (3457017/2500000), (23633713/10000000)⟩],
    .empty⟩

theorem checked3735 : row3735.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row3736 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9505827/10000000), (13290131/10000000), (72411/31250)⟩],
    .empty⟩

theorem checked3736 : row3736.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row3737 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9130601/10000000), (1276167/1000000), (5561637/2500000)⟩],
    .empty⟩

theorem checked3737 : row3737.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed266 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3724, checked3724⟩
  | ⟨1, _⟩ => ⟨row3725, checked3725⟩
  | ⟨2, _⟩ => ⟨row3726, checked3726⟩
  | ⟨3, _⟩ => ⟨row3727, checked3727⟩
  | ⟨4, _⟩ => ⟨row3728, checked3728⟩
  | ⟨5, _⟩ => ⟨row3729, checked3729⟩
  | ⟨6, _⟩ => ⟨row3730, checked3730⟩
  | ⟨7, _⟩ => ⟨row3731, checked3731⟩
  | ⟨8, _⟩ => ⟨row3732, checked3732⟩
  | ⟨9, _⟩ => ⟨row3733, checked3733⟩
  | ⟨10, _⟩ => ⟨row3734, checked3734⟩
  | ⟨11, _⟩ => ⟨row3735, checked3735⟩
  | ⟨12, _⟩ => ⟨row3736, checked3736⟩
  | ⟨13, _⟩ => ⟨row3737, checked3737⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
