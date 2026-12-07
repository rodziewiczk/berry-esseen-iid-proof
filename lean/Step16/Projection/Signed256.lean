module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3584 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10404783/5000000), (16919829/10000000), (5213769/1250000)⟩],
    .empty⟩

theorem checked3584 : row3584.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row3585 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20734063/10000000), (16867423/10000000), (1297113/312500)⟩],
    .empty⟩

theorem checked3585 : row3585.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row3586 : ProjectionRecord :=
  ⟨.defect,
    [⟨(517201/250000), (3364049/2000000), (258271/62500)⟩],
    .empty⟩

theorem checked3586 : row3586.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row3587 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20610243/10000000), (16701269/10000000), (20559543/5000000)⟩],
    .empty⟩

theorem checked3587 : row3587.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row3588 : ProjectionRecord :=
  ⟨.defect,
    [⟨(205617/100000), (4151439/2500000), (40932937/10000000)⟩],
    .empty⟩

theorem checked3588 : row3588.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row3589 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5119707/2500000), (16485023/10000000), (10181303/2500000)⟩],
    .empty⟩

theorem checked3589 : row3589.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row3590 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20427833/10000000), (8194829/5000000), (40537241/10000000)⟩],
    .empty⟩

theorem checked3590 : row3590.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row3591 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4069319/2000000), (8136133/5000000), (40330273/10000000)⟩],
    .empty⟩

theorem checked3591 : row3591.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row3592 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1014661/500000), (16177069/10000000), (8028109/2000000)⟩],
    .empty⟩

theorem checked3592 : row3592.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row3593 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20191991/10000000), (16046579/10000000), (319367/80000)⟩],
    .empty⟩

theorem checked3593 : row3593.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row3594 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20107263/10000000), (15930959/10000000), (39709543/10000000)⟩],
    .empty⟩

theorem checked3594 : row3594.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row3595 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9971781/5000000), (1583613/1000000), (19668961/5000000)⟩],
    .empty⟩

theorem checked3595 : row3595.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row3596 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19751183/10000000), (15721011/10000000), (4868321/1250000)⟩],
    .empty⟩

theorem checked3596 : row3596.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row3597 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3916809/2000000), (7813209/5000000), (38568883/10000000)⟩],
    .empty⟩

theorem checked3597 : row3597.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed256 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3584, checked3584⟩
  | ⟨1, _⟩ => ⟨row3585, checked3585⟩
  | ⟨2, _⟩ => ⟨row3586, checked3586⟩
  | ⟨3, _⟩ => ⟨row3587, checked3587⟩
  | ⟨4, _⟩ => ⟨row3588, checked3588⟩
  | ⟨5, _⟩ => ⟨row3589, checked3589⟩
  | ⟨6, _⟩ => ⟨row3590, checked3590⟩
  | ⟨7, _⟩ => ⟨row3591, checked3591⟩
  | ⟨8, _⟩ => ⟨row3592, checked3592⟩
  | ⟨9, _⟩ => ⟨row3593, checked3593⟩
  | ⟨10, _⟩ => ⟨row3594, checked3594⟩
  | ⟨11, _⟩ => ⟨row3595, checked3595⟩
  | ⟨12, _⟩ => ⟨row3596, checked3596⟩
  | ⟨13, _⟩ => ⟨row3597, checked3597⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
