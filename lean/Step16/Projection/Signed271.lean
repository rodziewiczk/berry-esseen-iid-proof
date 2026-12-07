module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3794 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3618637/5000000), (4695343/2500000), (2322669/1250000)⟩],
    .empty⟩

theorem checked3794 : row3794.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row3795 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7301471/10000000), (18572157/10000000), (18902037/10000000)⟩],
    .empty⟩

theorem checked3795 : row3795.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row3796 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7477791/10000000), (18100057/10000000), (19171993/10000000)⟩],
    .empty⟩

theorem checked3796 : row3796.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row3797 : ProjectionRecord :=
  ⟨.defect,
    [⟨(238721/312500), (17617627/10000000), (3877497/2000000)⟩],
    .empty⟩

theorem checked3797 : row3797.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row3798 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1550517/2000000), (17098121/10000000), (19524029/10000000)⟩],
    .empty⟩

theorem checked3798 : row3798.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row3799 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7849829/10000000), (16572747/10000000), (2451563/1250000)⟩],
    .empty⟩

theorem checked3799 : row3799.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row3800 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3981457/5000000), (8036473/5000000), (3936427/2000000)⟩],
    .empty⟩

theorem checked3800 : row3800.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row3801 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1003007/1250000), (3886397/2500000), (19679317/10000000)⟩],
    .empty⟩

theorem checked3801 : row3801.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row3802 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4062633/5000000), (15145409/10000000), (4951173/2500000)⟩],
    .empty⟩

theorem checked3802 : row3802.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row3803 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8271809/10000000), (7433047/5000000), (20081629/10000000)⟩],
    .empty⟩

theorem checked3803 : row3803.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row3804 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8400089/10000000), (14566771/10000000), (4063159/2000000)⟩],
    .empty⟩

theorem checked3804 : row3804.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row3805 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8475939/10000000), (3557023/2500000), (20480713/10000000)⟩,
     ⟨(1136939/2500000), (3738931/5000000), (2187699/2000000)⟩],
    .empty⟩

theorem checked3805 : row3805.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row3806 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(533079/625000), (6935837/5000000), (5150117/2500000)⟩],
    .empty⟩

theorem checked3806 : row3806.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row3807 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(8387883/10000000), (3375497/2500000), (4060083/2000000)⟩],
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

end Sharp.Step16.Projection
