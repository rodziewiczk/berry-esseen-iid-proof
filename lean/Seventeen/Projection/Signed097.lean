module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1358 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9614303/10000000), (14724083/10000000), (27717611/10000000)⟩],
    .empty⟩

theorem checked1358 : row1358.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row1359 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4804187/5000000), (14699773/10000000), (27649497/10000000)⟩],
    .empty⟩

theorem checked1359 : row1359.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row1360 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9572911/10000000), (58531/40000), (13776183/5000000)⟩],
    .empty⟩

theorem checked1360 : row1360.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row1361 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4782767/5000000), (3636173/2500000), (6870313/2500000)⟩],
    .empty⟩

theorem checked1361 : row1361.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row1362 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4778719/5000000), (3614187/2500000), (27408643/10000000)⟩],
    .empty⟩

theorem checked1362 : row1362.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row1363 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9548629/10000000), (14368921/10000000), (13667279/5000000)⟩],
    .empty⟩

theorem checked1363 : row1363.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row1364 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1903849/2000000), (7129671/5000000), (27240141/10000000)⟩],
    .empty⟩

theorem checked1364 : row1364.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row1365 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4754511/5000000), (70859/50000), (27163181/10000000)⟩],
    .empty⟩

theorem checked1365 : row1365.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row1366 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4749049/5000000), (14084389/10000000), (27084797/10000000)⟩],
    .empty⟩

theorem checked1366 : row1366.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row1367 : ProjectionRecord :=
  ⟨.defect,
    [⟨(23667/25000), (1397551/1000000), (26986357/10000000)⟩],
    .empty⟩

theorem checked1367 : row1367.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row1368 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2363623/2500000), (13888411/10000000), (13452599/5000000)⟩],
    .empty⟩

theorem checked1368 : row1368.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row1369 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9428163/10000000), (862591/625000), (214293/80000)⟩],
    .empty⟩

theorem checked1369 : row1369.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row1370 : ProjectionRecord :=
  ⟨.defect,
    [⟨(145947/156250), (1710611/1250000), (212403/80000)⟩],
    .empty⟩

theorem checked1370 : row1370.check Seed.band03.val.rho (Seed.band03.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row1371 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9279777/10000000), (3399571/2500000), (26338469/10000000)⟩],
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

end Sharp.Seventeen.Projection
