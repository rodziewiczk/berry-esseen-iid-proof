module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3794 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6026899/10000000), (18159201/10000000), (9029429/5000000)⟩],
    .empty⟩

theorem checked3794 : row3794.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row3795 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6114621/10000000), (455917/250000), (9188279/5000000)⟩],
    .empty⟩

theorem checked3795 : row3795.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row3796 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3116657/5000000), (17732193/10000000), (1861273/1000000)⟩],
    .empty⟩

theorem checked3796 : row3796.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row3797 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6366163/10000000), (17246409/10000000), (18822739/10000000)⟩],
    .empty⟩

theorem checked3797 : row3797.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row3798 : ProjectionRecord :=
  ⟨.defect,
    [⟨(32303/50000), (8363419/5000000), (18956187/10000000)⟩],
    .empty⟩

theorem checked3798 : row3798.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row3799 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1313537/2000000), (2028737/1250000), (3813437/2000000)⟩],
    .empty⟩

theorem checked3799 : row3799.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row3800 : ProjectionRecord :=
  ⟨.defect,
    [⟨(265279/400000), (15699409/10000000), (9552043/5000000)⟩],
    .empty⟩

theorem checked3800 : row3800.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row3801 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6679873/10000000), (7585861/5000000), (19095797/10000000)⟩],
    .empty⟩

theorem checked3801 : row3801.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row3802 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3395961/5000000), (14801903/10000000), (4809959/2500000)⟩],
    .empty⟩

theorem checked3802 : row3802.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row3803 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3443213/5000000), (2898553/2000000), (19478197/10000000)⟩],
    .empty⟩

theorem checked3803 : row3803.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row3804 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1398361/2000000), (7101211/5000000), (9849099/5000000)⟩],
    .empty⟩

theorem checked3804 : row3804.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row3805 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3527357/5000000), (3466873/2500000), (9925439/5000000)⟩],
    .empty⟩

theorem checked3805 : row3805.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row3806 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3549371/5000000), (135141/100000), (1247397/625000)⟩],
    .empty⟩

theorem checked3806 : row3806.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row3807 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1727091/2500000), (13146553/10000000), (4869499/2500000)⟩],
    .empty⟩

theorem checked3807 : row3807.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed271 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3794, checked3794⟩
  | ⟨1, _⟩ => ⟨row3795, checked3795⟩
  | ⟨2, _⟩ => ⟨row3796, checked3796⟩
  | ⟨3, _⟩ => ⟨row3797, checked3797⟩
  | ⟨4, _⟩ => ⟨row3798, checked3798⟩
  | ⟨5, _⟩ => ⟨row3799, checked3799⟩
  | ⟨6, _⟩ => ⟨row3800, checked3800⟩
  | ⟨7, _⟩ => ⟨row3801, checked3801⟩
  | ⟨8, _⟩ => ⟨row3802, checked3802⟩
  | ⟨9, _⟩ => ⟨row3803, checked3803⟩
  | ⟨10, _⟩ => ⟨row3804, checked3804⟩
  | ⟨11, _⟩ => ⟨row3805, checked3805⟩
  | ⟨12, _⟩ => ⟨row3806, checked3806⟩
  | ⟨13, _⟩ => ⟨row3807, checked3807⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
