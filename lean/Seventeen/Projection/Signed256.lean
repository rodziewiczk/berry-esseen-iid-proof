module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3584 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9709501/5000000), (4199919/2500000), (41609137/10000000)⟩],
    .empty⟩

theorem checked3584 : row3584.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row3585 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4837403/2500000), (837449/500000), (517599/125000)⟩],
    .empty⟩

theorem checked3585 : row3585.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row3586 : ProjectionRecord :=
  ⟨.defect,
    [⟨(301657/156250), (16702089/10000000), (41223769/10000000)⟩],
    .empty⟩

theorem checked3586 : row3586.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row3587 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19234491/10000000), (3316977/2000000), (20510397/5000000)⟩],
    .empty⟩

theorem checked3587 : row3587.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row3588 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4797141/2500000), (3297943/2000000), (40834743/10000000)⟩],
    .empty⟩

theorem checked3588 : row3588.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row3589 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19113521/10000000), (16371783/10000000), (40629159/10000000)⟩],
    .empty⟩

theorem checked3589 : row3589.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row3590 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9532649/5000000), (4069189/2500000), (40441279/10000000)⟩],
    .empty⟩

theorem checked3590 : row3590.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row3591 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4747399/2500000), (16160377/10000000), (8046997/2000000)⟩],
    .empty⟩

theorem checked3591 : row3591.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row3592 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9469571/5000000), (16065519/10000000), (40045343/10000000)⟩],
    .empty⟩

theorem checked3592 : row3592.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row3593 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9425813/5000000), (7970813/5000000), (7966189/2000000)⟩],
    .empty⟩

theorem checked3593 : row3593.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row3594 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4693359/2500000), (7913823/5000000), (19810399/5000000)⟩],
    .empty⟩

theorem checked3594 : row3594.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row3595 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3723849/2000000), (15733139/10000000), (9812257/2500000)⟩],
    .empty⟩

theorem checked3595 : row3595.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row3596 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2304977/1250000), (15619639/10000000), (303583/78125)⟩],
    .empty⟩

theorem checked3596 : row3596.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row3597 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18282413/10000000), (1940671/1250000), (38480781/10000000)⟩],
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

end Sharp.Seventeen.Projection
