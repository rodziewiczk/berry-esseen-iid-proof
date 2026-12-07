module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1442 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1705061/2500000), (7746297/5000000), (4317007/2000000)⟩],
    .empty⟩

theorem checked1442 : row1442.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row1443 : ProjectionRecord :=
  ⟨.defect,
    [⟨(681469/1000000), (15304963/10000000), (21530281/10000000)⟩],
    .empty⟩

theorem checked1443 : row1443.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row1444 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6826723/10000000), (7535937/5000000), (21488341/10000000)⟩],
    .empty⟩

theorem checked1444 : row1444.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row1445 : ProjectionRecord :=
  ⟨.defect,
    [⟨(683549/1000000), (3709707/2500000), (21436773/10000000)⟩],
    .empty⟩

theorem checked1445 : row1445.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row1446 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6820339/10000000), (14580531/10000000), (21353783/10000000)⟩],
    .empty⟩

theorem checked1446 : row1446.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row1447 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6822507/10000000), (14347857/10000000), (4256737/2000000)⟩],
    .empty⟩

theorem checked1447 : row1447.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row1448 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3410681/5000000), (14115483/10000000), (662643/312500)⟩],
    .empty⟩

theorem checked1448 : row1448.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row1449 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6786593/10000000), (865389/625000), (21084673/10000000)⟩],
    .empty⟩

theorem checked1449 : row1449.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row1450 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6778831/10000000), (6808267/5000000), (10494137/5000000)⟩],
    .empty⟩

theorem checked1450 : row1450.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row1451 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6747541/10000000), (668553/500000), (20862211/10000000)⟩],
    .empty⟩

theorem checked1451 : row1451.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row1452 : ProjectionRecord :=
  ⟨.defect,
    [⟨(673323/1000000), (13149941/10000000), (1037463/500000)⟩],
    .empty⟩

theorem checked1452 : row1452.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row1453 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3343439/5000000), (6447677/5000000), (20598163/10000000)⟩],
    .empty⟩

theorem checked1453 : row1453.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row1454 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6646273/10000000), (632597/500000), (10224343/5000000)⟩],
    .empty⟩

theorem checked1454 : row1454.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row1455 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3273387/5000000), (6216363/5000000), (4016431/2000000)⟩],
    .empty⟩

theorem checked1455 : row1455.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed103 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1442, checked1442⟩
  | ⟨1, _⟩ => ⟨row1443, checked1443⟩
  | ⟨2, _⟩ => ⟨row1444, checked1444⟩
  | ⟨3, _⟩ => ⟨row1445, checked1445⟩
  | ⟨4, _⟩ => ⟨row1446, checked1446⟩
  | ⟨5, _⟩ => ⟨row1447, checked1447⟩
  | ⟨6, _⟩ => ⟨row1448, checked1448⟩
  | ⟨7, _⟩ => ⟨row1449, checked1449⟩
  | ⟨8, _⟩ => ⟨row1450, checked1450⟩
  | ⟨9, _⟩ => ⟨row1451, checked1451⟩
  | ⟨10, _⟩ => ⟨row1452, checked1452⟩
  | ⟨11, _⟩ => ⟨row1453, checked1453⟩
  | ⟨12, _⟩ => ⟨row1454, checked1454⟩
  | ⟨13, _⟩ => ⟨row1455, checked1455⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
