module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1358 : ProjectionRecord :=
  ⟨.defect,
    [⟨(174341/156250), (7480899/5000000), (27925559/10000000)⟩],
    .empty⟩

theorem checked1358 : row1358.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row1359 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5576191/5000000), (14938103/10000000), (1392991/500000)⟩],
    .empty⟩

theorem checked1359 : row1359.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row1360 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11108129/10000000), (14860303/10000000), (27760977/10000000)⟩],
    .empty⟩

theorem checked1360 : row1360.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row1361 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11101119/10000000), (7384011/5000000), (6923107/2500000)⟩],
    .empty⟩

theorem checked1361 : row1361.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row1362 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1109333/1000000), (14676887/10000000), (13811237/5000000)⟩],
    .empty⟩

theorem checked1362 : row1362.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row1363 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11084767/10000000), (911789/625000), (27551131/10000000)⟩],
    .empty⟩

theorem checked1363 : row1363.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row1364 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1381181/1250000), (1809449/1250000), (3432109/1250000)⟩],
    .empty⟩

theorem checked1364 : row1364.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row1365 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11039349/10000000), (2877523/2000000), (2738283/1000000)⟩],
    .empty⟩

theorem checked1365 : row1365.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row1366 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1378561/1250000), (14299769/10000000), (3413431/1250000)⟩],
    .empty⟩

theorem checked1366 : row1366.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row1367 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11016871/10000000), (7106029/5000000), (13615371/5000000)⟩],
    .empty⟩

theorem checked1367 : row1367.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row1368 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5489383/5000000), (14099943/10000000), (13565737/5000000)⟩],
    .empty⟩

theorem checked1368 : row1368.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row1369 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5475233/5000000), (14012553/10000000), (13508149/5000000)⟩],
    .empty⟩

theorem checked1369 : row1369.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row1370 : ProjectionRecord :=
  ⟨.defect,
    [⟨(87067/80000), (217583/156250), (26809559/10000000)⟩],
    .empty⟩

theorem checked1370 : row1370.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row1371 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2694927/2500000), (3450983/2500000), (6642901/2500000)⟩],
    .empty⟩

theorem checked1371 : row1371.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed097 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1358, checked1358⟩
  | ⟨1, _⟩ => ⟨row1359, checked1359⟩
  | ⟨2, _⟩ => ⟨row1360, checked1360⟩
  | ⟨3, _⟩ => ⟨row1361, checked1361⟩
  | ⟨4, _⟩ => ⟨row1362, checked1362⟩
  | ⟨5, _⟩ => ⟨row1363, checked1363⟩
  | ⟨6, _⟩ => ⟨row1364, checked1364⟩
  | ⟨7, _⟩ => ⟨row1365, checked1365⟩
  | ⟨8, _⟩ => ⟨row1366, checked1366⟩
  | ⟨9, _⟩ => ⟨row1367, checked1367⟩
  | ⟨10, _⟩ => ⟨row1368, checked1368⟩
  | ⟨11, _⟩ => ⟨row1369, checked1369⟩
  | ⟨12, _⟩ => ⟨row1370, checked1370⟩
  | ⟨13, _⟩ => ⟨row1371, checked1371⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
