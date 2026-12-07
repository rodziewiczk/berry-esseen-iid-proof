module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1400 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7688751/10000000), (474811/312500), (24637907/10000000)⟩],
    .empty⟩

theorem checked1400 : row1400.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row1401 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7673101/10000000), (15077231/10000000), (24547503/10000000)⟩],
    .empty⟩

theorem checked1401 : row1401.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row1402 : ProjectionRecord :=
  ⟨.defect,
    [⟨(383687/500000), (14902267/10000000), (24471479/10000000)⟩],
    .empty⟩

theorem checked1402 : row1402.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row1403 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1911381/2500000), (229587/156250), (24361563/10000000)⟩],
    .empty⟩

theorem checked1403 : row1403.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row1404 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7642107/10000000), (145193/100000), (1517201/625000)⟩],
    .empty⟩

theorem checked1404 : row1404.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row1405 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3818337/5000000), (14345399/10000000), (24183807/10000000)⟩],
    .empty⟩

theorem checked1405 : row1405.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row1406 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1522249/2000000), (2830207/2000000), (24068377/10000000)⟩],
    .empty⟩

theorem checked1406 : row1406.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row1407 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1520363/2000000), (874067/625000), (4793439/2000000)⟩],
    .empty⟩

theorem checked1407 : row1407.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row1408 : ProjectionRecord :=
  ⟨.defect,
    [⟨(945621/1250000), (6894331/5000000), (23834393/10000000)⟩],
    .empty⟩

theorem checked1408 : row1408.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row1409 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7551603/10000000), (3405867/2500000), (23723833/10000000)⟩],
    .empty⟩

theorem checked1409 : row1409.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row1410 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1503727/2000000), (13437339/10000000), (2948763/1250000)⟩],
    .empty⟩

theorem checked1410 : row1410.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row1411 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7501413/10000000), (6636513/5000000), (23470513/10000000)⟩],
    .empty⟩

theorem checked1411 : row1411.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row1412 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3726621/5000000), (2617617/2000000), (23293329/10000000)⟩],
    .empty⟩

theorem checked1412 : row1412.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row1413 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1471613/2000000), (807799/625000), (5735007/2500000)⟩],
    .empty⟩

theorem checked1413 : row1413.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed100 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[4]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1400, checked1400⟩
  | ⟨1, _⟩ => ⟨row1401, checked1401⟩
  | ⟨2, _⟩ => ⟨row1402, checked1402⟩
  | ⟨3, _⟩ => ⟨row1403, checked1403⟩
  | ⟨4, _⟩ => ⟨row1404, checked1404⟩
  | ⟨5, _⟩ => ⟨row1405, checked1405⟩
  | ⟨6, _⟩ => ⟨row1406, checked1406⟩
  | ⟨7, _⟩ => ⟨row1407, checked1407⟩
  | ⟨8, _⟩ => ⟨row1408, checked1408⟩
  | ⟨9, _⟩ => ⟨row1409, checked1409⟩
  | ⟨10, _⟩ => ⟨row1410, checked1410⟩
  | ⟨11, _⟩ => ⟨row1411, checked1411⟩
  | ⟨12, _⟩ => ⟨row1412, checked1412⟩
  | ⟨13, _⟩ => ⟨row1413, checked1413⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
