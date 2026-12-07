module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3584 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4551979/2500000), (16698627/10000000), (4152419/1000000)⟩],
    .empty⟩

theorem checked3584 : row3584.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row3585 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1814373/1000000), (16649413/10000000), (2582757/625000)⟩],
    .empty⟩

theorem checked3585 : row3585.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row3586 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18102379/10000000), (3320553/2000000), (2571253/625000)⟩],
    .empty⟩

theorem checked3586 : row3586.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row3587 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18036137/10000000), (4121773/2500000), (20469097/5000000)⟩],
    .empty⟩

theorem checked3587 : row3587.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row3588 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8996281/5000000), (8196107/5000000), (20376113/5000000)⟩],
    .empty⟩

theorem checked3588 : row3588.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row3589 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4480831/2500000), (16276053/10000000), (10136989/2500000)⟩],
    .empty⟩

theorem checked3589 : row3589.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row3590 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17877589/10000000), (4045329/2500000), (20180077/5000000)⟩],
    .empty⟩

theorem checked3590 : row3590.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row3591 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8903709/5000000), (16066433/10000000), (10038737/2500000)⟩],
    .empty⟩

theorem checked3591 : row3591.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row3592 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3551917/2000000), (15971863/10000000), (39965379/10000000)⟩],
    .empty⟩

theorem checked3592 : row3592.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row3593 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8841799/5000000), (15854017/10000000), (1242369/312500)⟩],
    .empty⟩

theorem checked3593 : row3593.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row3594 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4402747/2500000), (15741437/10000000), (3954667/1000000)⟩],
    .empty⟩

theorem checked3594 : row3594.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row3595 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17465263/10000000), (15647203/10000000), (39174777/10000000)⟩],
    .empty⟩

theorem checked3595 : row3595.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row3596 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4324143/2500000), (15534631/10000000), (4848101/1250000)⟩],
    .empty⟩

theorem checked3596 : row3596.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row3597 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17147833/10000000), (15440633/10000000), (7681367/2000000)⟩],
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

end Sharp.Eighteen.Projection
