module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3668 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16763589/10000000), (1993277/1000000), (16680029/5000000)⟩],
    .empty⟩

theorem checked3668 : row3668.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row3669 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4183717/2500000), (19473787/10000000), (16521317/5000000)⟩],
    .empty⟩

theorem checked3669 : row3669.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row3670 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8341383/5000000), (19011279/10000000), (32698407/10000000)⟩],
    .empty⟩

theorem checked3670 : row3670.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row3671 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16615787/10000000), (18552049/10000000), (32333763/10000000)⟩],
    .empty⟩

theorem checked3671 : row3671.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row3672 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16530223/10000000), (9046663/5000000), (31947257/10000000)⟩],
    .empty⟩

theorem checked3672 : row3672.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row3673 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16422777/10000000), (17632649/10000000), (3153767/1000000)⟩],
    .empty⟩

theorem checked3673 : row3673.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row3674 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4065199/2500000), (8572537/5000000), (6217117/2000000)⟩],
    .empty⟩

theorem checked3674 : row3674.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row3675 : ProjectionRecord :=
  ⟨.defect,
    [⟨(806139/500000), (8345373/5000000), (30640247/10000000)⟩],
    .empty⟩

theorem checked3675 : row3675.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row3676 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15928921/10000000), (16225269/10000000), (30152929/10000000)⟩,
     ⟨(2136301/2000000), (11318217/10000000), (18743163/10000000)⟩],
    .empty⟩

theorem checked3676 : row3676.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row3677 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15759117/10000000), (15791113/10000000), (7418339/2500000)⟩,
     ⟨(5292741/5000000), (220159/200000), (18410147/10000000)⟩],
    .empty⟩

theorem checked3677 : row3677.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row3678 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7768039/5000000), (15331387/10000000), (3644303/1250000)⟩,
     ⟨(2618361/2500000), (10693967/10000000), (18047777/10000000)⟩],
    .empty⟩

theorem checked3678 : row3678.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row3679 : ProjectionRecord :=
  ⟨.defect,
    [⟨(955763/625000), (929359/625000), (28616429/10000000)⟩,
     ⟨(5175921/5000000), (51907/50000), (4417271/2500000)⟩],
    .empty⟩

theorem checked3679 : row3679.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row3680 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2994853/2000000), (14406813/10000000), (27967881/10000000)⟩,
     ⟨(79693/78125), (503193/500000), (3444791/2000000)⟩],
    .empty⟩

theorem checked3680 : row3680.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row3681 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(14376123/10000000), (872789/625000), (26811079/10000000)⟩],
    .empty⟩

theorem checked3681 : row3681.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed262 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3668, checked3668⟩
  | ⟨1, _⟩ => ⟨row3669, checked3669⟩
  | ⟨2, _⟩ => ⟨row3670, checked3670⟩
  | ⟨3, _⟩ => ⟨row3671, checked3671⟩
  | ⟨4, _⟩ => ⟨row3672, checked3672⟩
  | ⟨5, _⟩ => ⟨row3673, checked3673⟩
  | ⟨6, _⟩ => ⟨row3674, checked3674⟩
  | ⟨7, _⟩ => ⟨row3675, checked3675⟩
  | ⟨8, _⟩ => ⟨row3676, checked3676⟩
  | ⟨9, _⟩ => ⟨row3677, checked3677⟩
  | ⟨10, _⟩ => ⟨row3678, checked3678⟩
  | ⟨11, _⟩ => ⟨row3679, checked3679⟩
  | ⟨12, _⟩ => ⟨row3680, checked3680⟩
  | ⟨13, _⟩ => ⟨row3681, checked3681⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
