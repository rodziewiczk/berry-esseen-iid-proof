module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3150 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2431053/1250000), (8638031/5000000), (768041/200000)⟩],
    .empty⟩

theorem checked3150 : row3150.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row3151 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19353863/10000000), (8587751/5000000), (9535857/2500000)⟩],
    .empty⟩

theorem checked3151 : row3151.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row3152 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1204327/625000), (4250109/2500000), (37890021/10000000)⟩],
    .empty⟩

theorem checked3152 : row3152.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row3153 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19213581/10000000), (16850251/10000000), (18826851/5000000)⟩],
    .empty⟩

theorem checked3153 : row3153.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row3154 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19100617/10000000), (16659227/10000000), (934519/250000)⟩],
    .empty⟩

theorem checked3154 : row3154.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row3155 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1900739/1000000), (8242859/5000000), (37119213/10000000)⟩],
    .empty⟩

theorem checked3155 : row3155.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row3156 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9471357/5000000), (16336219/10000000), (36874537/10000000)⟩],
    .empty⟩

theorem checked3156 : row3156.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row3157 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18843943/10000000), (1616353/1000000), (36607829/10000000)⟩],
    .empty⟩

theorem checked3157 : row3157.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row3158 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3744301/2000000), (15975599/10000000), (18162811/5000000)⟩],
    .empty⟩

theorem checked3158 : row3158.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row3159 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4654431/2500000), (15804127/10000000), (3605421/1000000)⟩],
    .empty⟩

theorem checked3159 : row3159.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row3160 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3698347/2000000), (15618509/10000000), (35768251/10000000)⟩],
    .empty⟩

theorem checked3160 : row3160.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row3161 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18413223/10000000), (7735343/5000000), (7102203/2000000)⟩],
    .empty⟩

theorem checked3161 : row3161.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row3162 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18147051/10000000), (15300907/10000000), (34969421/10000000)⟩],
    .empty⟩

theorem checked3162 : row3162.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row3163 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2234103/1250000), (3782953/2500000), (6882487/2000000)⟩],
    .empty⟩

theorem checked3163 : row3163.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed225 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3150, checked3150⟩
  | ⟨1, _⟩ => ⟨row3151, checked3151⟩
  | ⟨2, _⟩ => ⟨row3152, checked3152⟩
  | ⟨3, _⟩ => ⟨row3153, checked3153⟩
  | ⟨4, _⟩ => ⟨row3154, checked3154⟩
  | ⟨5, _⟩ => ⟨row3155, checked3155⟩
  | ⟨6, _⟩ => ⟨row3156, checked3156⟩
  | ⟨7, _⟩ => ⟨row3157, checked3157⟩
  | ⟨8, _⟩ => ⟨row3158, checked3158⟩
  | ⟨9, _⟩ => ⟨row3159, checked3159⟩
  | ⟨10, _⟩ => ⟨row3160, checked3160⟩
  | ⟨11, _⟩ => ⟨row3161, checked3161⟩
  | ⟨12, _⟩ => ⟨row3162, checked3162⟩
  | ⟨13, _⟩ => ⟨row3163, checked3163⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
