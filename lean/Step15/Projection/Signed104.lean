module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1456 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3739029/5000000), (7903531/5000000), (20812467/10000000)⟩],
    .empty⟩

theorem checked1456 : row1456.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row1457 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3749901/5000000), (15626123/10000000), (20796387/10000000)⟩],
    .empty⟩

theorem checked1457 : row1457.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row1458 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1872617/2500000), (15345487/10000000), (20743301/10000000)⟩],
    .empty⟩

theorem checked1458 : row1458.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row1459 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3752267/5000000), (15094251/10000000), (20705799/10000000)⟩],
    .empty⟩

theorem checked1459 : row1459.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row1460 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1878669/2500000), (7421581/5000000), (20657849/10000000)⟩],
    .empty⟩

theorem checked1460 : row1460.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row1461 : ProjectionRecord :=
  ⟨.defect,
    [⟨(936731/1250000), (582531/400000), (20574189/10000000)⟩],
    .empty⟩

theorem checked1461 : row1461.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row1462 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7496039/10000000), (2862559/2000000), (20506149/10000000)⟩],
    .empty⟩

theorem checked1462 : row1462.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row1463 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7494227/10000000), (3515689/2500000), (20428339/10000000)⟩],
    .empty⟩

theorem checked1463 : row1463.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row1464 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1489719/2000000), (6885201/5000000), (4060763/2000000)⟩],
    .empty⟩

theorem checked1464 : row1464.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row1465 : ProjectionRecord :=
  ⟨.defect,
    [⟨(929847/1250000), (1352157/1000000), (10103643/5000000)⟩,
     ⟨(5038521/10000000), (8434139/10000000), (12062289/10000000)⟩],
    .empty⟩

theorem checked1465 : row1465.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row1466 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1849621/2500000), (13253947/10000000), (10038519/5000000)⟩,
     ⟨(5017151/10000000), (8278601/10000000), (5990741/5000000)⟩],
    .empty⟩

theorem checked1466 : row1466.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row1467 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7380729/10000000), (13016377/10000000), (19962603/10000000)⟩,
     ⟨(4997873/10000000), (8125501/10000000), (11910941/10000000)⟩],
    .empty⟩

theorem checked1467 : row1467.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row1468 : ProjectionRecord :=
  ⟨.defect,
    [⟨(915129/1250000), (12740107/10000000), (1980429/1000000)⟩,
     ⟨(2486731/5000000), (3983861/5000000), (11824359/10000000)⟩],
    .empty⟩

theorem checked1468 : row1468.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row1469 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3595723/5000000), (124771/100000), (9718261/5000000)⟩],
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

end Sharp.Step15.Projection
