module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2394 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1848001/2500000), (4334601/2500000), (20687267/10000000)⟩],
    .empty⟩

theorem checked2394 : row2394.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row2395 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7451127/10000000), (4258177/2500000), (10366999/5000000)⟩],
    .empty⟩

theorem checked2395 : row2395.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row2396 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7501889/10000000), (8324987/5000000), (20754211/10000000)⟩],
    .empty⟩

theorem checked2396 : row2396.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row2397 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3758673/5000000), (16237903/10000000), (20723733/10000000)⟩],
    .empty⟩

theorem checked2397 : row2397.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row2398 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1510057/2000000), (7926129/5000000), (20693449/10000000)⟩],
    .empty⟩

theorem checked2398 : row2398.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row2399 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3786959/5000000), (154657/100000), (10319473/5000000)⟩],
    .empty⟩

theorem checked2399 : row2399.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row2400 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7544007/10000000), (15032553/10000000), (20520589/10000000)⟩],
    .empty⟩

theorem checked2400 : row2400.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row2401 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1509717/2000000), (7322643/5000000), (4084057/2000000)⟩],
    .empty⟩

theorem checked2401 : row2401.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row2402 : ProjectionRecord :=
  ⟨.defect,
    [⟨(751749/1000000), (7115451/5000000), (4054887/2000000)⟩],
    .empty⟩

theorem checked2402 : row2402.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row2403 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7502847/10000000), (1731269/1250000), (20131209/10000000)⟩],
    .empty⟩

theorem checked2403 : row2403.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row2404 : ProjectionRecord :=
  ⟨.defect,
    [⟨(116451/156250), (2690573/2000000), (1994437/1000000)⟩],
    .empty⟩

theorem checked2404 : row2404.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row2405 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7377263/10000000), (6519979/5000000), (9861729/5000000)⟩],
    .empty⟩

theorem checked2405 : row2405.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row2406 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7309119/10000000), (12645179/10000000), (15599/8000)⟩],
    .empty⟩

theorem checked2406 : row2406.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row2407 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3561211/5000000), (3061141/2500000), (1187223/625000)⟩],
    .empty⟩

theorem checked2407 : row2407.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed171 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2394, checked2394⟩
  | ⟨1, _⟩ => ⟨row2395, checked2395⟩
  | ⟨2, _⟩ => ⟨row2396, checked2396⟩
  | ⟨3, _⟩ => ⟨row2397, checked2397⟩
  | ⟨4, _⟩ => ⟨row2398, checked2398⟩
  | ⟨5, _⟩ => ⟨row2399, checked2399⟩
  | ⟨6, _⟩ => ⟨row2400, checked2400⟩
  | ⟨7, _⟩ => ⟨row2401, checked2401⟩
  | ⟨8, _⟩ => ⟨row2402, checked2402⟩
  | ⟨9, _⟩ => ⟨row2403, checked2403⟩
  | ⟨10, _⟩ => ⟨row2404, checked2404⟩
  | ⟨11, _⟩ => ⟨row2405, checked2405⟩
  | ⟨12, _⟩ => ⟨row2406, checked2406⟩
  | ⟨13, _⟩ => ⟨row2407, checked2407⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
