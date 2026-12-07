module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4144 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13963/10000), (5157949/2500000), (31515417/10000000)⟩],
    .empty⟩

theorem checked4144 : row4144.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row4145 : ProjectionRecord :=
  ⟨.defect,
    [⟨(109383/78125), (2510373/1250000), (31280449/10000000)⟩],
    .empty⟩

theorem checked4145 : row4145.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row4146 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3503577/2500000), (19531547/10000000), (31006087/10000000)⟩],
    .empty⟩

theorem checked4146 : row4146.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row4147 : ProjectionRecord :=
  ⟨.defect,
    [⟨(874989/625000), (9487811/5000000), (30692331/10000000)⟩],
    .empty⟩

theorem checked4147 : row4147.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row4148 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1745509/1250000), (18421397/10000000), (15172843/5000000)⟩],
    .empty⟩

theorem checked4148 : row4148.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row4149 : ProjectionRecord :=
  ⟨.defect,
    [⟨(173769/125000), (17864571/10000000), (29963969/10000000)⟩],
    .empty⟩

theorem checked4149 : row4149.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row4150 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6909181/5000000), (17310763/10000000), (7388249/2500000)⟩],
    .empty⟩

theorem checked4150 : row4150.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row4151 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13679813/10000000), (16731507/10000000), (14545127/5000000)⟩],
    .empty⟩

theorem checked4151 : row4151.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row4152 : ProjectionRecord :=
  ⟨.defect,
    [⟨(338007/250000), (16174257/10000000), (3575081/1250000)⟩],
    .empty⟩

theorem checked4152 : row4152.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row4153 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13371833/10000000), (3911373/2500000), (7026747/2500000)⟩],
    .empty⟩

theorem checked4153 : row4153.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row4154 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13172359/10000000), (7547233/5000000), (27567767/10000000)⟩],
    .empty⟩

theorem checked4154 : row4154.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row4155 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12954821/10000000), (1454799/1000000), (135031/50000)⟩],
    .empty⟩

theorem checked4155 : row4155.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row4156 : ProjectionRecord :=
  ⟨.defect,
    [⟨(99391/78125), (7004091/5000000), (13212411/5000000)⟩],
    .empty⟩

theorem checked4156 : row4156.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row4157 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12107613/10000000), (13449617/10000000), (12582869/5000000)⟩],
    .empty⟩

theorem checked4157 : row4157.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed296 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4144, checked4144⟩
  | ⟨1, _⟩ => ⟨row4145, checked4145⟩
  | ⟨2, _⟩ => ⟨row4146, checked4146⟩
  | ⟨3, _⟩ => ⟨row4147, checked4147⟩
  | ⟨4, _⟩ => ⟨row4148, checked4148⟩
  | ⟨5, _⟩ => ⟨row4149, checked4149⟩
  | ⟨6, _⟩ => ⟨row4150, checked4150⟩
  | ⟨7, _⟩ => ⟨row4151, checked4151⟩
  | ⟨8, _⟩ => ⟨row4152, checked4152⟩
  | ⟨9, _⟩ => ⟨row4153, checked4153⟩
  | ⟨10, _⟩ => ⟨row4154, checked4154⟩
  | ⟨11, _⟩ => ⟨row4155, checked4155⟩
  | ⟨12, _⟩ => ⟨row4156, checked4156⟩
  | ⟨13, _⟩ => ⟨row4157, checked4157⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
