module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1400 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1918029/2000000), (3109647/2000000), (6236989/2500000)⟩],
    .empty⟩

theorem checked1400 : row1400.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row1401 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4783299/5000000), (7712857/5000000), (4970447/2000000)⟩],
    .empty⟩

theorem checked1401 : row1401.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row1402 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1913521/2000000), (7624857/5000000), (12387499/5000000)⟩],
    .empty⟩

theorem checked1402 : row1402.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row1403 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9526349/10000000), (15032921/10000000), (3082219/1250000)⟩],
    .empty⟩

theorem checked1403 : row1403.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row1404 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9522463/10000000), (3714403/2500000), (12285143/5000000)⟩],
    .empty⟩

theorem checked1404 : row1404.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row1405 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4758071/5000000), (14682657/10000000), (12238897/5000000)⟩],
    .empty⟩

theorem checked1405 : row1405.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row1406 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9480909/10000000), (2896169/2000000), (12178697/5000000)⟩],
    .empty⟩

theorem checked1406 : row1406.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row1407 : ProjectionRecord :=
  ⟨.defect,
    [⟨(29593/31250), (14306751/10000000), (3031901/1250000)⟩],
    .empty⟩

theorem checked1407 : row1407.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row1408 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9418199/10000000), (2819621/2000000), (6028853/2500000)⟩],
    .empty⟩

theorem checked1408 : row1408.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row1409 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9402293/10000000), (13931891/10000000), (12001963/5000000)⟩],
    .empty⟩

theorem checked1409 : row1409.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row1410 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4679029/5000000), (13740491/10000000), (1491593/625000)⟩],
    .empty⟩

theorem checked1410 : row1410.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row1411 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9337487/10000000), (6787569/5000000), (23745039/10000000)⟩,
     ⟨(1658601/2500000), (1151799/1250000), (3621999/2500000)⟩],
    .empty⟩

theorem checked1411 : row1411.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row1412 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4637473/5000000), (2676991/2000000), (4712689/2000000)⟩,
     ⟨(6609731/10000000), (4549511/5000000), (1438721/1000000)⟩],
    .empty⟩

theorem checked1412 : row1412.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row1413 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9160269/10000000), (1322059/1000000), (2321053/1000000)⟩],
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

end Sharp.Step15.Projection
