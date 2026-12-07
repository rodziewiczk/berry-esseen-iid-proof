module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4144 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1505379/1000000), (2600473/1250000), (31661391/10000000)⟩],
    .empty⟩

theorem checked4144 : row4144.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row4145 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15092391/10000000), (5063001/2500000), (31423087/10000000)⟩],
    .empty⟩

theorem checked4145 : row4145.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row4146 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15104699/10000000), (9848831/5000000), (31145579/10000000)⟩],
    .empty⟩

theorem checked4146 : row4146.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row4147 : ProjectionRecord :=
  ⟨.defect,
    [⟨(754337/500000), (3827663/2000000), (15414189/5000000)⟩],
    .empty⟩

theorem checked4147 : row4147.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row4148 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7523449/5000000), (116133/62500), (15239463/5000000)⟩],
    .empty⟩

theorem checked4148 : row4148.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row4149 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14977839/10000000), (901057/500000), (30094109/10000000)⟩],
    .empty⟩

theorem checked4149 : row4149.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row4150 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7443771/5000000), (8732287/5000000), (14840309/5000000)⟩],
    .empty⟩

theorem checked4150 : row4150.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row4151 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14735353/10000000), (4219913/2500000), (14606859/5000000)⟩],
    .empty⟩

theorem checked4151 : row4151.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row4152 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14560919/10000000), (8156737/5000000), (14360073/5000000)⟩],
    .empty⟩

theorem checked4152 : row4152.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row4153 : ProjectionRecord :=
  ⟨.defect,
    [⟨(115209/80000), (986381/625000), (28224357/10000000)⟩],
    .empty⟩

theorem checked4153 : row4153.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row4154 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14184253/10000000), (15226553/10000000), (27681461/10000000)⟩],
    .empty⟩

theorem checked4154 : row4154.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row4155 : ProjectionRecord :=
  ⟨.defect,
    [⟨(217941/156250), (458613/312500), (216931/80000)⟩],
    .empty⟩

theorem checked4155 : row4155.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row4156 : ProjectionRecord :=
  ⟨.defect,
    [⟨(273931/200000), (14131769/10000000), (26531937/10000000)⟩],
    .empty⟩

theorem checked4156 : row4156.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row4157 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3258907/2500000), (13567091/10000000), (12634693/5000000)⟩],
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

end Sharp.Step16.Projection
