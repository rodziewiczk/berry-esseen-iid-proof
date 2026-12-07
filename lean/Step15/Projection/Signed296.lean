module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4144 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8167977/5000000), (21007767/10000000), (31834947/10000000)⟩],
    .empty⟩

theorem checked4144 : row4144.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row4145 : ProjectionRecord :=
  ⟨.defect,
    [⟨(818743/500000), (20452531/10000000), (31592737/10000000)⟩],
    .empty⟩

theorem checked4145 : row4145.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row4146 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16385711/10000000), (2486851/1250000), (15655773/5000000)⟩],
    .empty⟩

theorem checked4146 : row4146.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row4147 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4090821/2500000), (9665731/5000000), (3873787/1250000)⟩],
    .empty⟩

theorem checked4147 : row4147.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row4148 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16318447/10000000), (18771159/10000000), (15318781/5000000)⟩],
    .empty⟩

theorem checked4148 : row4148.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row4149 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16241479/10000000), (9103573/5000000), (15124551/5000000)⟩],
    .empty⟩

theorem checked4149 : row4149.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row4150 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16142721/10000000), (17647377/10000000), (7458167/2500000)⟩],
    .empty⟩

theorem checked4150 : row4150.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row4151 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7987047/5000000), (17056841/10000000), (29360909/10000000)⟩],
    .empty⟩

theorem checked4151 : row4151.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row4152 : ProjectionRecord :=
  ⟨.defect,
    [⟨(78909/50000), (16479249/10000000), (28862701/10000000)⟩,
     ⟨(10297091/10000000), (11064697/10000000), (3582789/2000000)⟩],
    .empty⟩

theorem checked4152 : row4152.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row4153 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15608757/10000000), (15944841/10000000), (28364433/10000000)⟩,
     ⟨(1273257/1250000), (2137671/2000000), (1755517/1000000)⟩],
    .empty⟩

theorem checked4153 : row4153.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row4154 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15371197/10000000), (3076809/2000000), (6954311/2500000)⟩,
     ⟨(2513307/2500000), (10308021/10000000), (17157733/10000000)⟩],
    .empty⟩

theorem checked4154 : row4154.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row4155 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15113247/10000000), (185349/125000), (6812011/2500000)⟩,
     ⟨(495331/500000), (310677/312500), (3347491/2000000)⟩],
    .empty⟩

theorem checked4155 : row4155.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row4156 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14839341/10000000), (7139703/5000000), (26660059/10000000)⟩,
     ⟨(4873849/5000000), (9579283/10000000), (16296309/10000000)⟩],
    .empty⟩

theorem checked4156 : row4156.check Seed.band09.val.rho (Seed.band09.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row4157 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7062071/5000000), (2741519/2000000), (25393469/10000000)⟩],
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

end Sharp.Step15.Projection
