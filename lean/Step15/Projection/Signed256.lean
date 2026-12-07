module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3584 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22423209/10000000), (17063817/10000000), (41831267/10000000)⟩],
    .empty⟩

theorem checked3584 : row3584.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row3585 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4468087/2000000), (17009423/10000000), (41627191/10000000)⟩],
    .empty⟩

theorem checked3585 : row3585.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row3586 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1393229/625000), (1060119/625000), (5180351/1250000)⟩],
    .empty⟩

theorem checked3586 : row3586.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row3587 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11103229/5000000), (4210217/2500000), (20618509/5000000)⟩],
    .empty⟩

theorem checked3587 : row3587.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row3588 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4430997/2000000), (16744947/10000000), (164203/40000)⟩],
    .empty⟩

theorem checked3588 : row3588.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row3589 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2757123/1250000), (8308467/5000000), (20418617/5000000)⟩],
    .empty⟩

theorem checked3589 : row3589.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row3590 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4400577/2000000), (16521177/10000000), (8129831/2000000)⟩],
    .empty⟩

theorem checked3590 : row3590.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row3591 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21915399/10000000), (8201371/5000000), (40441509/10000000)⟩],
    .empty⟩

theorem checked3591 : row3591.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row3592 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5464687/2500000), (16307153/10000000), (40251681/10000000)⟩],
    .empty⟩

theorem checked3592 : row3592.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row3593 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5436651/2500000), (16173361/10000000), (40029453/10000000)⟩],
    .empty⟩

theorem checked3593 : row3593.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row3594 : ProjectionRecord :=
  ⟨.defect,
    [⟨(541353/250000), (1605581/1000000), (39816723/10000000)⟩],
    .empty⟩

theorem checked3594 : row3594.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row3595 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10739829/5000000), (15960597/10000000), (19722641/5000000)⟩],
    .empty⟩

theorem checked3595 : row3595.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row3596 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21272243/10000000), (15843569/10000000), (39052813/10000000)⟩],
    .empty⟩

theorem checked3596 : row3596.check Seed.band08.val.rho (Seed.band08.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row3597 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4218817/2000000), (7874297/5000000), (38675319/10000000)⟩],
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

end Sharp.Step15.Projection
