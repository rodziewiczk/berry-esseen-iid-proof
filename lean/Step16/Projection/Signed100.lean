module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1400 : ProjectionRecord :=
  ⟨.defect,
    [⟨(885417/1000000), (1925843/1250000), (24824121/10000000)⟩],
    .empty⟩

theorem checked1400 : row1400.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row1401 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4416931/5000000), (7643241/5000000), (24730481/10000000)⟩],
    .empty⟩

theorem checked1401 : row1401.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row1402 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8834721/10000000), (15110889/10000000), (986149/400000)⟩],
    .empty⟩

theorem checked1402 : row1402.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row1403 : ProjectionRecord :=
  ⟨.defect,
    [⟨(351949/400000), (1862147/1250000), (3067411/1250000)⟩],
    .empty⟩

theorem checked1403 : row1403.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row1404 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1759001/2000000), (588891/400000), (4890453/2000000)⟩],
    .empty⟩

theorem checked1404 : row1404.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row1405 : ProjectionRecord :=
  ⟨.defect,
    [⟨(549313/625000), (14547733/10000000), (24360201/10000000)⟩],
    .empty⟩

theorem checked1405 : row1405.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row1406 : ProjectionRecord :=
  ⟨.defect,
    [⟨(273679/312500), (7174043/5000000), (24241747/10000000)⟩],
    .empty⟩

theorem checked1406 : row1406.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row1407 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8747217/10000000), (14175241/10000000), (24139957/10000000)⟩],
    .empty⟩

theorem checked1407 : row1407.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row1408 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4350773/5000000), (13974061/10000000), (6000711/2500000)⟩],
    .empty⟩

theorem checked1408 : row1408.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row1409 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8686587/10000000), (6904123/5000000), (23891723/10000000)⟩],
    .empty⟩

theorem checked1409 : row1409.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row1410 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8646853/10000000), (13618901/10000000), (23755129/10000000)⟩],
    .empty⟩

theorem checked1410 : row1410.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row1411 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8627533/10000000), (6726977/5000000), (23635017/10000000)⟩],
    .empty⟩

theorem checked1411 : row1411.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row1412 : ProjectionRecord :=
  ⟨.defect,
    [⟨(428533/500000), (1658227/1250000), (23455149/10000000)⟩],
    .empty⟩

theorem checked1412 : row1412.check Seed.band03.val.rho (Seed.band03.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row1413 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1692663/2000000), (6550933/5000000), (2887759/1250000)⟩],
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

end Sharp.Step16.Projection
