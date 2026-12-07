module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1456 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1274037/2000000), (15534129/10000000), (10281731/5000000)⟩],
    .empty⟩

theorem checked1456 : row1456.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row1457 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6389249/10000000), (7677039/5000000), (20549071/10000000)⟩],
    .empty⟩

theorem checked1457 : row1457.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row1458 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3192071/5000000), (15077469/10000000), (160162/78125)⟩],
    .empty⟩

theorem checked1458 : row1458.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row1459 : ProjectionRecord :=
  ⟨.defect,
    [⟨(127929/200000), (14826853/10000000), (5116193/2500000)⟩],
    .empty⟩

theorem checked1459 : row1459.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row1460 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6405307/10000000), (14576389/10000000), (10209147/5000000)⟩],
    .empty⟩

theorem checked1460 : row1460.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row1461 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1278011/2000000), (2860099/2000000), (20339099/10000000)⟩],
    .empty⟩

theorem checked1461 : row1461.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row1462 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1597981/2500000), (14050653/10000000), (2534049/1250000)⟩],
    .empty⟩

theorem checked1462 : row1462.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row1463 : ProjectionRecord :=
  ⟨.defect,
    [⟨(255611/400000), (2760253/2000000), (10097927/5000000)⟩],
    .empty⟩

theorem checked1463 : row1463.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row1464 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1588699/2500000), (13514647/10000000), (5019277/2500000)⟩],
    .empty⟩

theorem checked1464 : row1464.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row1465 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1586529/2500000), (13274831/10000000), (4995429/2500000)⟩],
    .empty⟩

theorem checked1465 : row1465.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row1466 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6313699/10000000), (13013069/10000000), (9927749/5000000)⟩],
    .empty⟩

theorem checked1466 : row1466.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row1467 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6298053/10000000), (12776197/10000000), (19742079/10000000)⟩],
    .empty⟩

theorem checked1467 : row1467.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row1468 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1562541/2500000), (156319/125000), (19589217/10000000)⟩],
    .empty⟩

theorem checked1468 : row1468.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row1469 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6139261/10000000), (12246377/10000000), (9612089/5000000)⟩],
    .empty⟩

theorem checked1469 : row1469.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed104 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1456, checked1456⟩
  | ⟨1, _⟩ => ⟨row1457, checked1457⟩
  | ⟨2, _⟩ => ⟨row1458, checked1458⟩
  | ⟨3, _⟩ => ⟨row1459, checked1459⟩
  | ⟨4, _⟩ => ⟨row1460, checked1460⟩
  | ⟨5, _⟩ => ⟨row1461, checked1461⟩
  | ⟨6, _⟩ => ⟨row1462, checked1462⟩
  | ⟨7, _⟩ => ⟨row1463, checked1463⟩
  | ⟨8, _⟩ => ⟨row1464, checked1464⟩
  | ⟨9, _⟩ => ⟨row1465, checked1465⟩
  | ⟨10, _⟩ => ⟨row1466, checked1466⟩
  | ⟨11, _⟩ => ⟨row1467, checked1467⟩
  | ⟨12, _⟩ => ⟨row1468, checked1468⟩
  | ⟨13, _⟩ => ⟨row1469, checked1469⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
