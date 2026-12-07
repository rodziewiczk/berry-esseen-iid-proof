module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4144 : ProjectionRecord :=
  ⟨.defect,
    [⟨(649399/500000), (10229671/5000000), (31352991/10000000)⟩],
    .empty⟩

theorem checked4144 : row4144.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row4145 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3261393/2500000), (2492393/1250000), (31126467/10000000)⟩],
    .empty⟩

theorem checked4145 : row4145.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row4146 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2610221/2000000), (19390007/10000000), (1927371/625000)⟩],
    .empty⟩

theorem checked4146 : row4146.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row4147 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13030477/10000000), (3767357/2000000), (30509691/10000000)⟩],
    .empty⟩

theorem checked4147 : row4147.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row4148 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12988829/10000000), (2285591/1250000), (1205901/400000)⟩],
    .empty⟩

theorem checked4148 : row4148.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row4149 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6461027/5000000), (17730457/10000000), (29750073/10000000)⟩],
    .empty⟩

theorem checked4149 : row4149.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row4150 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6404111/5000000), (17154327/10000000), (29302761/10000000)⟩],
    .empty⟩

theorem checked4150 : row4150.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row4151 : ProjectionRecord :=
  ⟨.defect,
    [⟨(101583/80000), (2075973/1250000), (5768831/2000000)⟩],
    .empty⟩

theorem checked4151 : row4151.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row4152 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6270351/5000000), (8027071/5000000), (28338481/10000000)⟩],
    .empty⟩

theorem checked4152 : row4152.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row4153 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1236601/1000000), (3876199/2500000), (13904109/5000000)⟩],
    .empty⟩

theorem checked4153 : row4153.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row4154 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6085771/5000000), (2991531/2000000), (5450509/2000000)⟩],
    .empty⟩

theorem checked4154 : row4154.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row4155 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5980059/5000000), (1801873/1250000), (13337111/5000000)⟩],
    .empty⟩

theorem checked4155 : row4155.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row4156 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11732909/10000000), (6938771/5000000), (13037351/5000000)⟩],
    .empty⟩

theorem checked4156 : row4156.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row4157 : ProjectionRecord :=
  ⟨.defect,
    [⟨(139293/125000), (13325351/10000000), (2477461/1000000)⟩],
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

end Sharp.Eighteen.Projection
