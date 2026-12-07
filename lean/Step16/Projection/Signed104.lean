module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1456 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3438651/5000000), (15657419/10000000), (2584487/1250000)⟩],
    .empty⟩

theorem checked1456 : row1456.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row1457 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6897617/10000000), (3869241/2500000), (10330369/5000000)⟩],
    .empty⟩

theorem checked1457 : row1457.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row1458 : ProjectionRecord :=
  ⟨.defect,
    [⟨(172267/250000), (15198503/10000000), (5152557/2500000)⟩],
    .empty⟩

theorem checked1458 : row1458.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row1459 : ProjectionRecord :=
  ⟨.defect,
    [⟨(53936/78125), (3736901/2500000), (10286783/5000000)⟩],
    .empty⟩

theorem checked1459 : row1459.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row1460 : ProjectionRecord :=
  ⟨.defect,
    [⟨(432079/625000), (7348427/5000000), (20526419/10000000)⟩],
    .empty⟩

theorem checked1460 : row1460.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row1461 : ProjectionRecord :=
  ⟨.defect,
    [⟨(137911/200000), (14419123/10000000), (1022259/500000)⟩],
    .empty⟩

theorem checked1461 : row1461.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row1462 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6897567/10000000), (14168989/10000000), (10188933/5000000)⟩],
    .empty⟩

theorem checked1462 : row1462.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row1463 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6895839/10000000), (6959651/5000000), (81203/40000)⟩],
    .empty⟩

theorem checked1463 : row1463.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row1464 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3427901/5000000), (13630009/10000000), (10089663/5000000)⟩],
    .empty⟩

theorem checked1464 : row1464.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row1465 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1711647/2500000), (13385191/10000000), (2510427/1250000)⟩],
    .empty⟩

theorem checked1465 : row1465.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row1466 : ProjectionRecord :=
  ⟨.defect,
    [⟨(851329/1250000), (3280413/2500000), (2494419/1250000)⟩],
    .empty⟩

theorem checked1466 : row1466.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row1467 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3396999/5000000), (6442229/5000000), (1984147/1000000)⟩],
    .empty⟩

theorem checked1467 : row1467.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row1468 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3370389/5000000), (12611177/10000000), (19686081/10000000)⟩],
    .empty⟩

theorem checked1468 : row1468.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row1469 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6621281/10000000), (12350257/10000000), (3863957/2000000)⟩],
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

end Sharp.Step16.Projection
