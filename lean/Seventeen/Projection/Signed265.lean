module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3710 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11563851/10000000), (19730743/10000000), (1122469/400000)⟩],
    .empty⟩

theorem checked3710 : row3710.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row3711 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2904489/2500000), (19224469/10000000), (5588381/2000000)⟩],
    .empty⟩

theorem checked3711 : row3711.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row3712 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2336297/2000000), (18736259/10000000), (13902463/5000000)⟩],
    .empty⟩

theorem checked3712 : row3712.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row3713 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2338489/2000000), (18215583/10000000), (27604507/10000000)⟩],
    .empty⟩

theorem checked3713 : row3713.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row3714 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2921303/2500000), (17694983/10000000), (1094783/400000)⟩],
    .empty⟩

theorem checked3714 : row3714.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row3715 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1460837/1250000), (429991/250000), (3390271/1250000)⟩],
    .empty⟩

theorem checked3715 : row3715.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row3716 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2909659/2500000), (104231/62500), (13409849/5000000)⟩],
    .empty⟩

theorem checked3716 : row3716.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row3717 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5770013/5000000), (16126627/10000000), (13231649/5000000)⟩],
    .empty⟩

theorem checked3717 : row3717.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row3718 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5725581/5000000), (7809153/5000000), (652483/250000)⟩],
    .empty⟩

theorem checked3718 : row3718.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row3719 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2836353/2500000), (7558247/5000000), (12854441/5000000)⟩],
    .empty⟩

theorem checked3719 : row3719.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row3720 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2798047/2500000), (2918159/2000000), (202163/80000)⟩],
    .empty⟩

theorem checked3720 : row3720.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row3721 : ProjectionRecord :=
  ⟨.defect,
    [⟨(276283/250000), (1409349/1000000), (24828897/10000000)⟩],
    .empty⟩

theorem checked3721 : row3721.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row3722 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2173097/2000000), (3393641/2500000), (24342839/10000000)⟩],
    .empty⟩

theorem checked3722 : row3722.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row3723 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10419881/10000000), (3265097/2500000), (11664573/5000000)⟩],
    .empty⟩

theorem checked3723 : row3723.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed265 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[9]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3710, checked3710⟩
  | ⟨1, _⟩ => ⟨row3711, checked3711⟩
  | ⟨2, _⟩ => ⟨row3712, checked3712⟩
  | ⟨3, _⟩ => ⟨row3713, checked3713⟩
  | ⟨4, _⟩ => ⟨row3714, checked3714⟩
  | ⟨5, _⟩ => ⟨row3715, checked3715⟩
  | ⟨6, _⟩ => ⟨row3716, checked3716⟩
  | ⟨7, _⟩ => ⟨row3717, checked3717⟩
  | ⟨8, _⟩ => ⟨row3718, checked3718⟩
  | ⟨9, _⟩ => ⟨row3719, checked3719⟩
  | ⟨10, _⟩ => ⟨row3720, checked3720⟩
  | ⟨11, _⟩ => ⟨row3721, checked3721⟩
  | ⟨12, _⟩ => ⟨row3722, checked3722⟩
  | ⟨13, _⟩ => ⟨row3723, checked3723⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
