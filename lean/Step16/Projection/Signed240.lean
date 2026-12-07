module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3360 : ProjectionRecord :=
  ⟨.defect,
    [⟨(665183/1000000), (3647939/2000000), (16630807/10000000)⟩],
    .empty⟩

theorem checked3360 : row3360.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row3361 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1328661/2000000), (9008999/5000000), (16947251/10000000)⟩],
    .empty⟩

theorem checked3361 : row3361.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row3362 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6560369/10000000), (17590147/10000000), (17218713/10000000)⟩],
    .empty⟩

theorem checked3362 : row3362.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row3363 : ProjectionRecord :=
  ⟨.defect,
    [⟨(812119/1250000), (17125773/10000000), (17418089/10000000)⟩],
    .empty⟩

theorem checked3363 : row3363.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row3364 : ProjectionRecord :=
  ⟨.defect,
    [⟨(52979/80000), (4171901/2500000), (4402009/2500000)⟩],
    .empty⟩

theorem checked3364 : row3364.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row3365 : ProjectionRecord :=
  ⟨.defect,
    [⟨(209471/312500), (2026509/1250000), (17726149/10000000)⟩],
    .empty⟩

theorem checked3365 : row3365.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row3366 : ProjectionRecord :=
  ⟨.defect,
    [⟨(85109/125000), (15775253/10000000), (17838859/10000000)⟩],
    .empty⟩

theorem checked3366 : row3366.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row3367 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6950659/10000000), (3869181/2500000), (9042283/5000000)⟩],
    .empty⟩

theorem checked3367 : row3367.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row3368 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1773831/2500000), (7620547/5000000), (9200039/5000000)⟩],
    .empty⟩

theorem checked3368 : row3368.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row3369 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3613893/5000000), (7493619/5000000), (4670027/2500000)⟩],
    .empty⟩

theorem checked3369 : row3369.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row3370 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7315177/10000000), (229457/156250), (755871/400000)⟩],
    .empty⟩

theorem checked3370 : row3370.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row3371 : ProjectionRecord :=
  ⟨.defect,
    [⟨(927533/1250000), (14397327/10000000), (4776137/2500000)⟩,
     ⟨(50601/125000), (1481319/2000000), (10197019/10000000)⟩],
    .empty⟩

theorem checked3371 : row3371.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row3372 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3755247/5000000), (352347/250000), (19275533/10000000)⟩],
    .empty⟩

theorem checked3372 : row3372.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row3373 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7487397/10000000), (13752777/10000000), (19229791/10000000)⟩],
    .empty⟩

theorem checked3373 : row3373.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed240 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3360, checked3360⟩
  | ⟨1, _⟩ => ⟨row3361, checked3361⟩
  | ⟨2, _⟩ => ⟨row3362, checked3362⟩
  | ⟨3, _⟩ => ⟨row3363, checked3363⟩
  | ⟨4, _⟩ => ⟨row3364, checked3364⟩
  | ⟨5, _⟩ => ⟨row3365, checked3365⟩
  | ⟨6, _⟩ => ⟨row3366, checked3366⟩
  | ⟨7, _⟩ => ⟨row3367, checked3367⟩
  | ⟨8, _⟩ => ⟨row3368, checked3368⟩
  | ⟨9, _⟩ => ⟨row3369, checked3369⟩
  | ⟨10, _⟩ => ⟨row3370, checked3370⟩
  | ⟨11, _⟩ => ⟨row3371, checked3371⟩
  | ⟨12, _⟩ => ⟨row3372, checked3372⟩
  | ⟨13, _⟩ => ⟨row3373, checked3373⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
