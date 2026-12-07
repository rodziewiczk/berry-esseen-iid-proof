module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3374 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7762453/10000000), (9382681/5000000), (3236771/2000000)⟩],
    .empty⟩

theorem checked3374 : row3374.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row3375 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7769661/10000000), (18586723/10000000), (16514451/10000000)⟩],
    .empty⟩

theorem checked3375 : row3375.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row3376 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7687443/10000000), (4544451/2500000), (4201943/2500000)⟩],
    .empty⟩

theorem checked3376 : row3376.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row3377 : ProjectionRecord :=
  ⟨.defect,
    [⟨(474847/625000), (1775959/1000000), (17058899/10000000)⟩],
    .empty⟩

theorem checked3377 : row3377.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row3378 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3733627/5000000), (8652421/5000000), (8620163/5000000)⟩],
    .empty⟩

theorem checked3378 : row3378.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row3379 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3770709/5000000), (8451287/5000000), (8715757/5000000)⟩],
    .empty⟩

theorem checked3379 : row3379.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row3380 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7712863/10000000), (3332059/2000000), (277677/156250)⟩],
    .empty⟩

theorem checked3380 : row3380.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row3381 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7919553/10000000), (16482873/10000000), (4542073/2500000)⟩],
    .empty⟩

theorem checked3381 : row3381.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row3382 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1615871/2000000), (4063923/2500000), (18502393/10000000)⟩,
     ⟨(2398469/5000000), (54799/62500), (539101/500000)⟩],
    .empty⟩

theorem checked3382 : row3382.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row3383 : ProjectionRecord :=
  ⟨.defect,
    [⟨(822749/1000000), (16010057/10000000), (18802613/10000000)⟩,
     ⟨(1215207/2500000), (4282411/5000000), (10847789/10000000)⟩],
    .empty⟩

theorem checked3383 : row3383.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row3384 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8362731/10000000), (1968337/1250000), (4767077/2500000)⟩,
     ⟨(612763/1250000), (417773/500000), (10845511/10000000)⟩],
    .empty⟩

theorem checked3384 : row3384.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row3385 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8484017/10000000), (7733203/5000000), (9649477/5000000)⟩,
     ⟨(197381/400000), (814049/1000000), (10818831/10000000)⟩],
    .empty⟩

theorem checked3385 : row3385.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row3386 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2147613/2500000), (7585029/5000000), (19494139/10000000)⟩,
     ⟨(991557/2000000), (7920701/10000000), (672933/625000)⟩],
    .empty⟩

theorem checked3386 : row3386.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row3387 : ProjectionRecord :=
  ⟨.defect,
    [⟨(859279/1000000), (14826991/10000000), (19510247/10000000)⟩,
     ⟨(122923/250000), (7686823/10000000), (1051869/1000000)⟩],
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

end Sharp.Step15.Projection
