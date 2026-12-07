module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3150 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16809103/10000000), (3399609/2000000), (3817031/1000000)⟩],
    .empty⟩

theorem checked3150 : row3150.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row3151 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2092121/1250000), (4228041/2500000), (37920417/10000000)⟩],
    .empty⟩

theorem checked3151 : row3151.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row3152 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8331827/5000000), (16739851/10000000), (1506747/400000)⟩],
    .empty⟩

theorem checked3152 : row3152.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row3153 : ProjectionRecord :=
  ⟨.defect,
    [⟨(415349/250000), (16590717/10000000), (18716391/5000000)⟩],
    .empty⟩

theorem checked3153 : row3153.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row3154 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8262803/5000000), (4102627/2500000), (18584201/5000000)⟩],
    .empty⟩

theorem checked3154 : row3154.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row3155 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16446651/10000000), (324821/200000), (7381961/2000000)⟩],
    .empty⟩

theorem checked3155 : row3155.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row3156 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8194527/5000000), (8046287/5000000), (9166373/2500000)⟩],
    .empty⟩

theorem checked3156 : row3156.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row3157 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3261041/2000000), (995243/625000), (36401669/10000000)⟩],
    .empty⟩

theorem checked3157 : row3157.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row3158 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8100887/5000000), (3935213/2500000), (57797/16000)⟩],
    .empty⟩

theorem checked3158 : row3158.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row3159 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16113463/10000000), (15573301/10000000), (35854509/10000000)⟩],
    .empty⟩

theorem checked3159 : row3159.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row3160 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16006947/10000000), (3848147/2500000), (35572199/10000000)⟩],
    .empty⟩

theorem checked3160 : row3160.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row3161 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15937251/10000000), (15245771/10000000), (141261/40000)⟩],
    .empty⟩

theorem checked3161 : row3161.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row3162 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7852989/5000000), (1507983/1000000), (34775591/10000000)⟩],
    .empty⟩

theorem checked3162 : row3162.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row3163 : ProjectionRecord :=
  ⟨.defect,
    [⟨(483363/312500), (7457267/5000000), (17110239/5000000)⟩],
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

end Sharp.Seventeen.Projection
