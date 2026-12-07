module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3150 : ProjectionRecord :=
  ⟨.defect,
    [⟨(98429/62500), (8446643/5000000), (1523269/400000)⟩],
    .empty⟩

theorem checked3150 : row3150.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row3151 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15682099/10000000), (16809339/10000000), (37833331/10000000)⟩],
    .empty⟩

theorem checked3151 : row3151.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row3152 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15614133/10000000), (16638723/10000000), (37582841/10000000)⟩],
    .empty⟩

theorem checked3152 : row3152.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row3153 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15566969/10000000), (16490003/10000000), (18673557/5000000)⟩],
    .empty⟩

theorem checked3153 : row3153.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row3154 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15490147/10000000), (16316369/10000000), (37087977/10000000)⟩],
    .empty⟩

theorem checked3154 : row3154.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row3155 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3854193/2500000), (16148501/10000000), (9207633/2500000)⟩],
    .empty⟩

theorem checked3155 : row3155.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row3156 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1920271/1250000), (800021/500000), (36586359/10000000)⟩],
    .empty⟩

theorem checked3156 : row3156.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row3157 : ProjectionRecord :=
  ⟨.defect,
    [⟨(382091/250000), (15832819/10000000), (36323263/10000000)⟩],
    .empty⟩

theorem checked3157 : row3157.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row3158 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3797051/2500000), (7826119/5000000), (36046589/10000000)⟩],
    .empty⟩

theorem checked3158 : row3158.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row3159 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7552987/5000000), (15486223/10000000), (7155813/2000000)⟩],
    .empty⟩

theorem checked3159 : row3159.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row3160 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7503559/5000000), (15307487/10000000), (1419929/400000)⟩],
    .empty⟩

theorem checked3160 : row3160.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row3161 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1494113/1000000), (7580529/5000000), (8810347/2500000)⟩],
    .empty⟩

theorem checked3161 : row3161.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row3162 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14724007/10000000), (7498309/5000000), (17351247/5000000)⟩],
    .empty⟩

theorem checked3162 : row3162.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row3163 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2900039/2000000), (14832807/10000000), (17074061/5000000)⟩],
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

end Sharp.Eighteen.Projection
