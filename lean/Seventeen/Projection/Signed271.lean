module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3794 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3257747/5000000), (2286681/1250000), (18193419/10000000)⟩],
    .empty⟩

theorem checked3794 : row3794.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row3795 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1321697/2000000), (9185359/5000000), (18510149/10000000)⟩],
    .empty⟩

theorem checked3795 : row3795.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row3796 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6733891/10000000), (17865949/10000000), (9371829/5000000)⟩],
    .empty⟩

theorem checked3796 : row3796.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row3797 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1719109/2500000), (86907/50000), (18952601/10000000)⟩],
    .empty⟩

theorem checked3797 : row3797.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row3798 : ProjectionRecord :=
  ⟨.defect,
    [⟨(279061/400000), (16861657/10000000), (763349/400000)⟩],
    .empty⟩

theorem checked3798 : row3798.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row3799 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1418443/2000000), (16366457/10000000), (3838869/2000000)⟩],
    .empty⟩

theorem checked3799 : row3799.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row3800 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7160343/10000000), (3167177/2000000), (19229251/10000000)⟩],
    .empty⟩

theorem checked3800 : row3800.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row3801 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7211089/10000000), (15308131/10000000), (19219139/10000000)⟩],
    .empty⟩

theorem checked3801 : row3801.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row3802 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3665069/5000000), (1493843/1000000), (9680861/5000000)⟩],
    .empty⟩

theorem checked3802 : row3802.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row3803 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7428327/10000000), (3656861/2500000), (2449687/1250000)⟩],
    .empty⟩

theorem checked3803 : row3803.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row3804 : ProjectionRecord :=
  ⟨.defect,
    [⟨(377011/500000), (7166827/5000000), (619273/312500)⟩],
    .empty⟩

theorem checked3804 : row3804.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row3805 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1521067/2000000), (2799587/2000000), (2495933/1250000)⟩],
    .empty⟩

theorem checked3805 : row3805.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row3806 : ProjectionRecord :=
  ⟨.defect,
    [⟨(478127/625000), (852709/625000), (5018197/2500000)⟩],
    .empty⟩

theorem checked3806 : row3806.check Seed.band08.val.rho (Seed.band08.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row3807 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7446563/10000000), (13274921/10000000), (9796213/5000000)⟩],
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

end Sharp.Seventeen.Projection
