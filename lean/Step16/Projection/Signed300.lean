module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4200 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10843719/10000000), (20532951/10000000), (24725787/10000000)⟩],
    .empty⟩

theorem checked4200 : row4200.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row4201 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2754933/2500000), (312619/156250), (2484631/1000000)⟩],
    .empty⟩

theorem checked4201 : row4201.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row4202 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11212553/10000000), (9736853/5000000), (24937759/10000000)⟩],
    .empty⟩

theorem checked4202 : row4202.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row4203 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5670477/5000000), (18900649/10000000), (6235867/2500000)⟩],
    .empty⟩

theorem checked4203 : row4203.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row4204 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11403681/10000000), (3657999/2000000), (3108451/1250000)⟩],
    .empty⟩

theorem checked4204 : row4204.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row4205 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11479417/10000000), (17708459/10000000), (24770159/10000000)⟩],
    .empty⟩

theorem checked4205 : row4205.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row4206 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11527841/10000000), (17124353/10000000), (24624763/10000000)⟩],
    .empty⟩

theorem checked4206 : row4206.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row4207 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11513293/10000000), (515931/312500), (24409443/10000000)⟩],
    .empty⟩

theorem checked4207 : row4207.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row4208 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11467839/10000000), (7946083/5000000), (24149171/10000000)⟩],
    .empty⟩

theorem checked4208 : row4208.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row4209 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2849797/2500000), (955981/625000), (11925629/5000000)⟩],
    .empty⟩

theorem checked4209 : row4209.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row4210 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2826063/2500000), (7353671/5000000), (11757701/5000000)⟩],
    .empty⟩

theorem checked4210 : row4210.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row4211 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11224909/10000000), (886799/625000), (726757/312500)⟩,
     ⟨(3315213/5000000), (849611/1000000), (6692847/5000000)⟩],
    .empty⟩

theorem checked4211 : row4211.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row4212 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2245949/2000000), (3455167/2500000), (23269289/10000000)⟩],
    .empty⟩

theorem checked4212 : row4212.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row4213 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2748209/2500000), (3353457/2500000), (22872609/10000000)⟩],
    .empty⟩

theorem checked4213 : row4213.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed300 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4200, checked4200⟩
  | ⟨1, _⟩ => ⟨row4201, checked4201⟩
  | ⟨2, _⟩ => ⟨row4202, checked4202⟩
  | ⟨3, _⟩ => ⟨row4203, checked4203⟩
  | ⟨4, _⟩ => ⟨row4204, checked4204⟩
  | ⟨5, _⟩ => ⟨row4205, checked4205⟩
  | ⟨6, _⟩ => ⟨row4206, checked4206⟩
  | ⟨7, _⟩ => ⟨row4207, checked4207⟩
  | ⟨8, _⟩ => ⟨row4208, checked4208⟩
  | ⟨9, _⟩ => ⟨row4209, checked4209⟩
  | ⟨10, _⟩ => ⟨row4210, checked4210⟩
  | ⟨11, _⟩ => ⟨row4211, checked4211⟩
  | ⟨12, _⟩ => ⟨row4212, checked4212⟩
  | ⟨13, _⟩ => ⟨row4213, checked4213⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
