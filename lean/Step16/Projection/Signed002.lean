module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row28 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4519261/10000000), (6249089/5000000), (410341/250000)⟩],
    .empty⟩

theorem checked28 : row28.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row29 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4520403/10000000), (6245447/5000000), (8206079/5000000)⟩],
    .empty⟩

theorem checked29 : row29.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row30 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4521471/10000000), (12483317/10000000), (8205177/5000000)⟩],
    .empty⟩

theorem checked30 : row30.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row31 : ProjectionRecord :=
  ⟨.defect,
    [⟨(904493/2000000), (12475449/10000000), (4102057/2500000)⟩,
     ⟨(836947/2500000), (3825459/5000000), (2001059/2000000)⟩],
    .empty⟩

theorem checked31 : row31.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row32 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4523383/10000000), (6224403/5000000), (820289/500000)⟩,
     ⟨(1674287/5000000), (3819827/5000000), (200307/200000)⟩],
    .empty⟩

theorem checked32 : row32.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row33 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2262113/5000000), (12406267/10000000), (16403013/10000000)⟩,
     ⟨(3349351/10000000), (3809917/5000000), (1002527/1000000)⟩],
    .empty⟩

theorem checked33 : row33.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row34 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4524993/10000000), (9891/8000), (16399927/10000000)⟩,
     ⟨(3350119/10000000), (7599977/10000000), (2007011/2000000)⟩],
    .empty⟩

theorem checked34 : row34.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row35 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1131421/2500000), (1540157/1250000), (16396523/10000000)⟩,
     ⟨(837719/2500000), (7580083/10000000), (2008941/2000000)⟩],
    .empty⟩

theorem checked35 : row35.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row36 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2263149/5000000), (6139393/5000000), (8196401/5000000)⟩,
     ⟨(3351623/10000000), (945019/1250000), (502711/500000)⟩],
    .empty⟩

theorem checked36 : row36.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row37 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1131709/2500000), (611817/500000), (3277753/2000000)⟩,
     ⟨(670359/2000000), (3770093/5000000), (40241/40000)⟩],
    .empty⟩

theorem checked37 : row37.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row38 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4497819/10000000), (6079283/5000000), (16330503/10000000)⟩,
     ⟨(1673177/5000000), (1879061/2500000), (1003567/1000000)⟩],
    .empty⟩

theorem checked38 : row38.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row39 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2244111/5000000), (1514521/1250000), (8141561/5000000)⟩,
     ⟨(834993/2500000), (3747413/5000000), (5001603/5000000)⟩],
    .empty⟩

theorem checked39 : row39.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row40 : ProjectionRecord :=
  ⟨.defect,
    [⟨(559819/1250000), (3018449/2500000), (8117717/5000000)⟩,
     ⟨(3333317/10000000), (7471609/10000000), (9970247/10000000)⟩],
    .empty⟩

theorem checked40 : row40.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row41 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4468811/10000000), (12031451/10000000), (16187443/10000000)⟩,
     ⟨(831259/2500000), (1860979/2500000), (9933213/10000000)⟩],
    .empty⟩

theorem checked41 : row41.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed002 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[2]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row28, checked28⟩
  | ⟨1, _⟩ => ⟨row29, checked29⟩
  | ⟨2, _⟩ => ⟨row30, checked30⟩
  | ⟨3, _⟩ => ⟨row31, checked31⟩
  | ⟨4, _⟩ => ⟨row32, checked32⟩
  | ⟨5, _⟩ => ⟨row33, checked33⟩
  | ⟨6, _⟩ => ⟨row34, checked34⟩
  | ⟨7, _⟩ => ⟨row35, checked35⟩
  | ⟨8, _⟩ => ⟨row36, checked36⟩
  | ⟨9, _⟩ => ⟨row37, checked37⟩
  | ⟨10, _⟩ => ⟨row38, checked38⟩
  | ⟨11, _⟩ => ⟨row39, checked39⟩
  | ⟨12, _⟩ => ⟨row40, checked40⟩
  | ⟨13, _⟩ => ⟨row41, checked41⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
