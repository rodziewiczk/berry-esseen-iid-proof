module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3374 : ProjectionRecord :=
  ⟨.defect,
    [⟨(177223/250000), (18595269/10000000), (1000223/625000)⟩],
    .empty⟩

theorem checked3374 : row3374.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row3375 : ProjectionRecord :=
  ⟨.defect,
    [⟨(886651/1250000), (18416131/10000000), (2041937/1250000)⟩],
    .empty⟩

theorem checked3375 : row3375.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row3376 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7013277/10000000), (1800521/1000000), (519673/312500)⟩],
    .empty⟩

theorem checked3376 : row3376.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row3377 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1731699/2500000), (17585453/10000000), (16881833/10000000)⟩],
    .empty⟩

theorem checked3377 : row3377.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row3378 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6804939/10000000), (17130909/10000000), (17066121/10000000)⟩],
    .empty⟩

theorem checked3378 : row3378.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row3379 : ProjectionRecord :=
  ⟨.defect,
    [⟨(859279/1250000), (4181641/2500000), (107861/62500)⟩],
    .empty⟩

theorem checked3379 : row3379.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row3380 : ProjectionRecord :=
  ⟨.defect,
    [⟨(175861/250000), (8241923/5000000), (4399899/2500000)⟩],
    .empty⟩

theorem checked3380 : row3380.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row3381 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1445047/2000000), (3260761/2000000), (4499097/2500000)⟩],
    .empty⟩

theorem checked3381 : row3381.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row3382 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7374603/10000000), (16075779/10000000), (1833197/1000000)⟩],
    .empty⟩

theorem checked3382 : row3382.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row3383 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7513067/10000000), (15829277/10000000), (3726709/2000000)⟩,
     ⟨(4451367/10000000), (8434917/10000000), (10634483/10000000)⟩],
    .empty⟩

theorem checked3383 : row3383.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row3384 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7639479/10000000), (15565037/10000000), (18900469/10000000)⟩,
     ⟨(897259/2000000), (8225911/10000000), (663939/625000)⟩],
    .empty⟩

theorem checked3384 : row3384.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row3385 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3876423/5000000), (3056773/2000000), (19132217/10000000)⟩,
     ⟨(902593/2000000), (4005791/5000000), (10586889/10000000)⟩],
    .empty⟩

theorem checked3385 : row3385.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row3386 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7852331/10000000), (2997329/2000000), (19328377/10000000)⟩,
     ⟨(906227/2000000), (3896361/5000000), (10525253/10000000)⟩],
    .empty⟩

theorem checked3386 : row3386.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row3387 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(982107/1250000), (14644561/10000000), (19346567/10000000)⟩],
    .empty⟩

theorem checked3387 : row3387.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed241 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[17]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3374, checked3374⟩
  | ⟨1, _⟩ => ⟨row3375, checked3375⟩
  | ⟨2, _⟩ => ⟨row3376, checked3376⟩
  | ⟨3, _⟩ => ⟨row3377, checked3377⟩
  | ⟨4, _⟩ => ⟨row3378, checked3378⟩
  | ⟨5, _⟩ => ⟨row3379, checked3379⟩
  | ⟨6, _⟩ => ⟨row3380, checked3380⟩
  | ⟨7, _⟩ => ⟨row3381, checked3381⟩
  | ⟨8, _⟩ => ⟨row3382, checked3382⟩
  | ⟨9, _⟩ => ⟨row3383, checked3383⟩
  | ⟨10, _⟩ => ⟨row3384, checked3384⟩
  | ⟨11, _⟩ => ⟨row3385, checked3385⟩
  | ⟨12, _⟩ => ⟨row3386, checked3386⟩
  | ⟨13, _⟩ => ⟨row3387, checked3387⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
