module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1442 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8010511/10000000), (1977781/1250000), (21880169/10000000)⟩],
    .empty⟩

theorem checked1442 : row1442.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row1443 : ProjectionRecord :=
  ⟨.defect,
    [⟨(200727/250000), (15650719/10000000), (873959/400000)⟩],
    .empty⟩

theorem checked1443 : row1443.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row1444 : ProjectionRecord :=
  ⟨.defect,
    [⟨(400843/500000), (15382927/10000000), (5445751/2500000)⟩],
    .empty⟩

theorem checked1444 : row1444.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row1445 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1605671/2000000), (15144453/10000000), (10866731/5000000)⟩],
    .empty⟩

theorem checked1445 : row1445.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row1446 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4018131/5000000), (931647/625000), (2167497/1000000)⟩],
    .empty⟩

theorem checked1446 : row1446.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row1447 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8013551/10000000), (7320013/5000000), (4316571/2000000)⟩],
    .empty⟩

theorem checked1447 : row1447.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row1448 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2003557/2500000), (14402933/10000000), (21507153/10000000)⟩],
    .empty⟩

theorem checked1448 : row1448.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row1449 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3985733/5000000), (282483/200000), (427733/200000)⟩],
    .empty⟩

theorem checked1449 : row1449.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row1450 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7964897/10000000), (1736049/1250000), (10647263/5000000)⟩],
    .empty⟩

theorem checked1450 : row1450.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row1451 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1982057/2500000), (2725313/2000000), (10585143/5000000)⟩,
     ⟨(1089199/2000000), (870031/1000000), (12716159/10000000)⟩],
    .empty⟩

theorem checked1451 : row1451.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row1452 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3957231/5000000), (13401723/10000000), (1053121/500000)⟩,
     ⟨(1357483/2500000), (1069383/1250000), (12652227/10000000)⟩],
    .empty⟩

theorem checked1452 : row1452.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row1453 : ProjectionRecord :=
  ⟨.defect,
    [⟨(785911/1000000), (13138767/10000000), (10456223/5000000)⟩,
     ⟨(1081743/2000000), (1050623/1250000), (6286233/5000000)⟩],
    .empty⟩

theorem checked1453 : row1453.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row1454 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1567651/2000000), (6457731/5000000), (10394793/5000000)⟩,
     ⟨(5388893/10000000), (4129849/5000000), (6248659/5000000)⟩],
    .empty⟩

theorem checked1454 : row1454.check Seed.band03.val.rho (Seed.band03.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row1455 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1925903/2500000), (158331/125000), (20413279/10000000)⟩],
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

end Sharp.Step15.Projection
