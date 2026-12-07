module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3304 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1897311/2000000), (9534897/5000000), (11135901/5000000)⟩],
    .empty⟩

theorem checked3304 : row3304.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row3305 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9607431/10000000), (9332203/5000000), (22375907/10000000)⟩],
    .empty⟩

theorem checked3305 : row3305.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row3306 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9713261/10000000), (18185567/10000000), (5609419/2500000)⟩],
    .empty⟩

theorem checked3306 : row3306.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row3307 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9802953/10000000), (177027/100000), (22458627/10000000)⟩],
    .empty⟩

theorem checked3307 : row3307.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row3308 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4937821/5000000), (3443309/2000000), (22440301/10000000)⟩],
    .empty⟩

theorem checked3308 : row3308.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row3309 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9930681/10000000), (16727839/10000000), (11192123/5000000)⟩],
    .empty⟩

theorem checked3309 : row3309.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row3310 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2482751/2500000), (16205949/10000000), (22264669/10000000)⟩],
    .empty⟩

theorem checked3310 : row3310.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row3311 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9949567/10000000), (15714351/10000000), (1106901/500000)⟩],
    .empty⟩

theorem checked3311 : row3311.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row3312 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9910203/10000000), (237321/156250), (21949189/10000000)⟩],
    .empty⟩

theorem checked3312 : row3312.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row3313 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9855871/10000000), (7335321/5000000), (10865761/5000000)⟩],
    .empty⟩

theorem checked3313 : row3313.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row3314 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9780731/10000000), (7082503/5000000), (4296387/2000000)⟩,
     ⟨(364981/625000), (4175987/5000000), (12428339/10000000)⟩],
    .empty⟩

theorem checked3314 : row3314.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row3315 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9711683/10000000), (13689119/10000000), (2652727/1250000)⟩,
     ⟨(723753/1250000), (25193/31250), (12239301/10000000)⟩],
    .empty⟩

theorem checked3315 : row3315.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row3316 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9716433/10000000), (13358217/10000000), (10598907/5000000)⟩],
    .empty⟩

theorem checked3316 : row3316.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row3317 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9561139/10000000), (2606947/2000000), (10451341/5000000)⟩],
    .empty⟩

theorem checked3317 : row3317.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed236 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3304, checked3304⟩
  | ⟨1, _⟩ => ⟨row3305, checked3305⟩
  | ⟨2, _⟩ => ⟨row3306, checked3306⟩
  | ⟨3, _⟩ => ⟨row3307, checked3307⟩
  | ⟨4, _⟩ => ⟨row3308, checked3308⟩
  | ⟨5, _⟩ => ⟨row3309, checked3309⟩
  | ⟨6, _⟩ => ⟨row3310, checked3310⟩
  | ⟨7, _⟩ => ⟨row3311, checked3311⟩
  | ⟨8, _⟩ => ⟨row3312, checked3312⟩
  | ⟨9, _⟩ => ⟨row3313, checked3313⟩
  | ⟨10, _⟩ => ⟨row3314, checked3314⟩
  | ⟨11, _⟩ => ⟨row3315, checked3315⟩
  | ⟨12, _⟩ => ⟨row3316, checked3316⟩
  | ⟨13, _⟩ => ⟨row3317, checked3317⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
