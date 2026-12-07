module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row28 : ProjectionRecord :=
  ⟨.defect,
    [⟨(975199/2500000), (12313611/10000000), (16241423/10000000)⟩],
    .empty⟩

theorem checked28 : row28.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row29 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3901811/10000000), (492259/400000), (8120067/5000000)⟩],
    .empty⟩

theorem checked29 : row29.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row30 : ProjectionRecord :=
  ⟨.defect,
    [⟨(97569/250000), (6149523/5000000), (16238521/10000000)⟩],
    .empty⟩

theorem checked30 : row30.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row31 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1951821/5000000), (6145663/5000000), (2029573/1250000)⟩],
    .empty⟩

theorem checked31 : row31.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row32 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1952229/5000000), (12264791/10000000), (8117163/5000000)⟩],
    .empty⟩

theorem checked32 : row32.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row33 : ProjectionRecord :=
  ⟨.defect,
    [⟨(488151/1250000), (1527791/1250000), (8115873/5000000)⟩],
    .empty⟩

theorem checked33 : row33.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row34 : ProjectionRecord :=
  ⟨.defect,
    [⟨(390589/1000000), (761243/625000), (8114423/5000000)⟩],
    .empty⟩

theorem checked34 : row34.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row35 : ProjectionRecord :=
  ⟨.defect,
    [⟨(781301/2000000), (12137471/10000000), (8112813/5000000)⟩],
    .empty⟩

theorem checked35 : row35.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row36 : ProjectionRecord :=
  ⟨.defect,
    [⟨(976763/2500000), (6047539/5000000), (2027761/1250000)⟩],
    .empty⟩

theorem checked36 : row36.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row37 : ProjectionRecord :=
  ⟨.defect,
    [⟨(976883/2500000), (1205271/1000000), (16218233/10000000)⟩],
    .empty⟩

theorem checked37 : row37.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row38 : ProjectionRecord :=
  ⟨.defect,
    [⟨(155397/400000), (5989833/5000000), (4041091/2500000)⟩],
    .empty⟩

theorem checked38 : row38.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row39 : ProjectionRecord :=
  ⟨.defect,
    [⟨(969109/2500000), (11938469/10000000), (16116999/10000000)⟩],
    .empty⟩

theorem checked39 : row39.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row40 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1933941/5000000), (11898093/10000000), (8034663/5000000)⟩],
    .empty⟩

theorem checked40 : row40.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row41 : ProjectionRecord :=
  ⟨.defect,
    [⟨(771853/2000000), (1482217/1250000), (4005337/2500000)⟩],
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

end Sharp.Eighteen.Projection
