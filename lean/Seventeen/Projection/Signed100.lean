module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1400 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8228063/10000000), (7645193/5000000), (6180577/2500000)⟩],
    .empty⟩

theorem checked1400 : row1400.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row1401 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8210333/10000000), (7586019/5000000), (24630421/10000000)⟩],
    .empty⟩

theorem checked1401 : row1401.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row1402 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8211071/10000000), (2999357/2000000), (24554063/10000000)⟩],
    .empty⟩

theorem checked1402 : row1402.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row1403 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1635869/2000000), (3696437/2500000), (381907/156250)⟩],
    .empty⟩

theorem checked1403 : row1403.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row1404 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4087891/5000000), (1461119/1000000), (380553/156250)⟩],
    .empty⟩

theorem checked1404 : row1404.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row1405 : ProjectionRecord :=
  ⟨.defect,
    [⟨(51063/62500), (7218497/5000000), (4852737/2000000)⟩],
    .empty⟩

theorem checked1405 : row1405.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row1406 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8142009/10000000), (889949/625000), (6036717/2500000)⟩],
    .empty⟩

theorem checked1406 : row1406.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row1407 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8132067/10000000), (14071119/10000000), (24045409/10000000)⟩],
    .empty⟩

theorem checked1407 : row1407.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row1408 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8091221/10000000), (13872489/10000000), (11955303/5000000)⟩],
    .empty⟩

theorem checked1408 : row1408.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row1409 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8077103/10000000), (13707009/10000000), (2379979/1000000)⟩],
    .empty⟩

theorem checked1409 : row1409.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row1410 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4020531/5000000), (13519403/10000000), (5916187/2500000)⟩],
    .empty⟩

theorem checked1410 : row1410.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row1411 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8022851/10000000), (6677399/5000000), (11772459/5000000)⟩],
    .empty⟩

theorem checked1411 : row1411.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row1412 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3985349/5000000), (13168389/10000000), (23366503/10000000)⟩],
    .empty⟩

theorem checked1412 : row1412.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row1413 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7869803/10000000), (1300479/1000000), (230133/100000)⟩],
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

end Sharp.Seventeen.Projection
