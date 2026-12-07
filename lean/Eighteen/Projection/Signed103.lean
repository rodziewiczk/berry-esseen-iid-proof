module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1442 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3180301/5000000), (15391359/10000000), (21493893/10000000)⟩],
    .empty⟩

theorem checked1442 : row1442.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row1443 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3178237/5000000), (15205421/10000000), (5360229/2500000)⟩],
    .empty⟩

theorem checked1443 : row1443.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row1444 : ProjectionRecord :=
  ⟨.defect,
    [⟨(636779/1000000), (7486301/5000000), (5349879/2500000)⟩],
    .empty⟩

theorem checked1444 : row1444.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row1445 : ProjectionRecord :=
  ⟨.defect,
    [⟨(255041/400000), (3684957/2500000), (21348467/10000000)⟩],
    .empty⟩

theorem checked1445 : row1445.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row1446 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6362829/10000000), (7241563/5000000), (4253431/2000000)⟩],
    .empty⟩

theorem checked1446 : row1446.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row1447 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3182421/5000000), (1425073/1000000), (2119753/1000000)⟩],
    .empty⟩

theorem checked1447 : row1447.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row1448 : ProjectionRecord :=
  ⟨.defect,
    [⟨(636373/1000000), (7009319/5000000), (168951/80000)⟩],
    .empty⟩

theorem checked1448 : row1448.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row1449 : ProjectionRecord :=
  ⟨.defect,
    [⟨(633267/1000000), (6875871/5000000), (10500623/5000000)⟩],
    .empty⟩

theorem checked1449 : row1449.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row1450 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6325321/10000000), (3381553/2500000), (2613157/1250000)⟩],
    .empty⟩

theorem checked1450 : row1450.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row1451 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3148441/5000000), (13282267/10000000), (20780721/10000000)⟩],
    .empty⟩

theorem checked1451 : row1451.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row1452 : ProjectionRecord :=
  ⟨.defect,
    [⟨(39271/62500), (13061441/10000000), (20668141/10000000)⟩],
    .empty⟩

theorem checked1452 : row1452.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row1453 : ProjectionRecord :=
  ⟨.defect,
    [⟨(780169/1250000), (1280913/1000000), (10259597/5000000)⟩],
    .empty⟩

theorem checked1453 : row1453.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row1454 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6204109/10000000), (3141809/2500000), (5092789/2500000)⟩],
    .empty⟩

theorem checked1454 : row1454.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row1455 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1222057/2000000), (6174167/5000000), (20004543/10000000)⟩],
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

end Sharp.Eighteen.Projection
