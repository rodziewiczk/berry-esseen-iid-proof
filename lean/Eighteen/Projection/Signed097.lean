module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1358 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8992873/10000000), (2924437/2000000), (27624377/10000000)⟩],
    .empty⟩

theorem checked1358 : row1358.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row1359 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2246917/2500000), (7300153/5000000), (27557719/10000000)⟩],
    .empty⟩

theorem checked1359 : row1359.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row1360 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2239083/2500000), (7268357/5000000), (27463691/10000000)⟩],
    .empty⟩

theorem checked1360 : row1360.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row1361 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8949751/10000000), (14450073/10000000), (3424247/1250000)⟩],
    .empty⟩

theorem checked1361 : row1361.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row1362 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8942487/10000000), (2872703/2000000), (1366137/500000)⟩],
    .empty⟩

theorem checked1362 : row1362.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row1363 : ProjectionRecord :=
  ⟨.defect,
    [⟨(558409/625000), (14277047/10000000), (109/40)⟩],
    .empty⟩

theorem checked1363 : row1363.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row1364 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4454131/5000000), (2833993/2000000), (27157933/10000000)⟩],
    .empty⟩

theorem checked1364 : row1364.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row1365 : ProjectionRecord :=
  ⟨.defect,
    [⟨(355959/400000), (352093/250000), (3385283/1250000)⟩],
    .empty⟩

theorem checked1365 : row1365.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row1366 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8889021/10000000), (13997579/10000000), (5401029/2000000)⟩],
    .empty⟩

theorem checked1366 : row1366.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row1367 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1107613/1250000), (6945547/5000000), (13454481/5000000)⟩],
    .empty⟩

theorem checked1367 : row1367.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row1368 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4424817/5000000), (13805207/10000000), (3353627/1250000)⟩],
    .empty⟩

theorem checked1368 : row1368.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row1369 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2205887/2500000), (6859719/5000000), (1068281/400000)⟩],
    .empty⟩

theorem checked1369 : row1369.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row1370 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8743529/10000000), (3401467/2500000), (6618741/2500000)⟩],
    .empty⟩

theorem checked1370 : row1370.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row1371 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8687009/10000000), (6760197/5000000), (26265563/10000000)⟩],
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

end Sharp.Eighteen.Projection
