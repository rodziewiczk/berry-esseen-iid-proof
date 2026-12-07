module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3794 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7942151/10000000), (9485627/5000000), (18772093/10000000)⟩],
    .empty⟩

theorem checked3794 : row3794.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row3795 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4004731/5000000), (18762283/10000000), (763629/400000)⟩],
    .empty⟩

theorem checked3795 : row3795.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row3796 : ProjectionRecord :=
  ⟨.defect,
    [⟨(328051/400000), (4573059/2500000), (4839857/2500000)⟩],
    .empty⟩

theorem checked3796 : row3796.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row3797 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8376287/10000000), (1781131/1000000), (78293/40000)⟩],
    .empty⟩

theorem checked3797 : row3797.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row3798 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2124383/2500000), (4322871/2500000), (39413/20000)⟩],
    .empty⟩

theorem checked3798 : row3798.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row3799 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2150349/2500000), (8382929/5000000), (9895963/5000000)⟩],
    .empty⟩

theorem checked3799 : row3799.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row3800 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8724949/10000000), (16267741/10000000), (3972107/2000000)⟩],
    .empty⟩

theorem checked3800 : row3800.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row3801 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8790231/10000000), (7870103/5000000), (4963781/2500000)⟩],
    .empty⟩

theorem checked3801 : row3801.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row3802 : ProjectionRecord :=
  ⟨.defect,
    [⟨(555999/625000), (15338249/10000000), (19976659/10000000)⟩],
    .empty⟩

theorem checked3802 : row3802.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row3803 : ProjectionRecord :=
  ⟨.defect,
    [⟨(282901/312500), (15059901/10000000), (5063077/2500000)⟩],
    .empty⟩

theorem checked3803 : row3803.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row3804 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1838029/2000000), (14761537/10000000), (2560669/1250000)⟩,
     ⟨(123887/250000), (7857341/10000000), (11242511/10000000)⟩],
    .empty⟩

theorem checked3804 : row3804.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row3805 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4634337/5000000), (14415161/10000000), (20647597/10000000)⟩,
     ⟨(1243821/2500000), (1522013/2000000), (11173451/10000000)⟩],
    .empty⟩

theorem checked3805 : row3805.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row3806 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4661181/5000000), (1757137/1250000), (20764319/10000000)⟩,
     ⟨(4983631/10000000), (3679813/5000000), (2214413/2000000)⟩],
    .empty⟩

theorem checked3806 : row3806.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row3807 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4584367/5000000), (427697/312500), (20463569/10000000)⟩],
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

end Sharp.Step15.Projection
