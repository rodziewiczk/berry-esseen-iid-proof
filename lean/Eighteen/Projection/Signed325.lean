module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4550 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8807341/5000000), (1292889/625000), (61569/16000)⟩],
    .empty⟩

theorem checked4550 : row4550.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row4551 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8756283/5000000), (20171151/10000000), (1186307/312500)⟩],
    .empty⟩

theorem checked4551 : row4551.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row4552 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8711127/5000000), (1230247/625000), (37442869/10000000)⟩],
    .empty⟩

theorem checked4552 : row4552.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row4553 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3456001/2000000), (19169551/10000000), (18440833/5000000)⟩],
    .empty⟩

theorem checked4553 : row4553.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row4554 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17147209/10000000), (9340327/5000000), (4540019/1250000)⟩],
    .empty⟩

theorem checked4554 : row4554.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row4555 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16970259/10000000), (3634263/2000000), (35723237/10000000)⟩],
    .empty⟩

theorem checked4555 : row4555.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row4556 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16773453/10000000), (17671391/10000000), (17553869/5000000)⟩],
    .empty⟩

theorem checked4556 : row4556.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row4557 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16560299/10000000), (17182393/10000000), (4309559/1250000)⟩],
    .empty⟩

theorem checked4557 : row4557.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row4558 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4082917/2500000), (834807/500000), (16915213/5000000)⟩],
    .empty⟩

theorem checked4558 : row4558.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row4559 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1608847/1000000), (16213111/10000000), (16585277/5000000)⟩],
    .empty⟩

theorem checked4559 : row4559.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row4560 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7916603/5000000), (15735023/10000000), (32498797/10000000)⟩],
    .empty⟩

theorem checked4560 : row4560.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row4561 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7768519/5000000), (304771/200000), (31796361/10000000)⟩],
    .empty⟩

theorem checked4561 : row4561.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row4562 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7553679/5000000), (7384719/5000000), (1541503/500000)⟩],
    .empty⟩

theorem checked4562 : row4562.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row4563 : ProjectionRecord :=
  ⟨.defect,
    [⟨(899707/625000), (14284347/10000000), (1174731/400000)⟩],
    .empty⟩

theorem checked4563 : row4563.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed325 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4550, checked4550⟩
  | ⟨1, _⟩ => ⟨row4551, checked4551⟩
  | ⟨2, _⟩ => ⟨row4552, checked4552⟩
  | ⟨3, _⟩ => ⟨row4553, checked4553⟩
  | ⟨4, _⟩ => ⟨row4554, checked4554⟩
  | ⟨5, _⟩ => ⟨row4555, checked4555⟩
  | ⟨6, _⟩ => ⟨row4556, checked4556⟩
  | ⟨7, _⟩ => ⟨row4557, checked4557⟩
  | ⟨8, _⟩ => ⟨row4558, checked4558⟩
  | ⟨9, _⟩ => ⟨row4559, checked4559⟩
  | ⟨10, _⟩ => ⟨row4560, checked4560⟩
  | ⟨11, _⟩ => ⟨row4561, checked4561⟩
  | ⟨12, _⟩ => ⟨row4562, checked4562⟩
  | ⟨13, _⟩ => ⟨row4563, checked4563⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
