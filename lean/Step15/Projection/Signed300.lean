module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4200 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1478489/1250000), (20735009/10000000), (24912877/10000000)⟩],
    .empty⟩

theorem checked4200 : row4200.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row4201 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6008087/5000000), (4041691/2000000), (25029857/10000000)⟩],
    .empty⟩

theorem checked4201 : row4201.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row4202 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12226383/10000000), (9838077/5000000), (25120473/10000000)⟩],
    .empty⟩

theorem checked4202 : row4202.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row4203 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12363831/10000000), (19102111/10000000), (2512313/1000000)⟩],
    .empty⟩

theorem checked4203 : row4203.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row4204 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3106791/2500000), (9243957/5000000), (5008419/2000000)⟩],
    .empty⟩

theorem checked4204 : row4204.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row4205 : ProjectionRecord :=
  ⟨.defect,
    [⟨(625417/500000), (1790549/1000000), (12471051/5000000)⟩],
    .empty⟩

theorem checked4205 : row4205.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row4206 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12560317/10000000), (3464103/2000000), (12397189/5000000)⟩],
    .empty⟩

theorem checked4206 : row4206.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row4207 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12542019/10000000), (8351609/5000000), (6143813/2500000)⟩],
    .empty⟩

theorem checked4207 : row4207.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row4208 : ProjectionRecord :=
  ⟨.defect,
    [⟨(499591/400000), (1005139/625000), (6077713/2500000)⟩],
    .empty⟩

theorem checked4208 : row4208.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row4209 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12413643/10000000), (7738361/5000000), (12004799/5000000)⟩,
     ⟨(1845329/2500000), (4670513/5000000), (1421223/1000000)⟩],
    .empty⟩

theorem checked4209 : row4209.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row4210 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6154701/5000000), (186071/125000), (5917653/2500000)⟩,
     ⟨(1821441/2500000), (4478081/5000000), (348369/250000)⟩],
    .empty⟩

theorem checked4210 : row4210.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row4211 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6109251/5000000), (718113/500000), (5851657/2500000)⟩,
     ⟨(7243321/10000000), (8634371/10000000), (13693911/10000000)⟩],
    .empty⟩

theorem checked4211 : row4211.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row4212 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12220357/10000000), (13992149/10000000), (11708703/5000000)⟩,
     ⟨(902627/1250000), (8348983/10000000), (13499261/10000000)⟩],
    .empty⟩

theorem checked4212 : row4212.check Seed.band09.val.rho (Seed.band09.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row4213 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(11961897/10000000), (13582061/10000000), (11509339/5000000)⟩],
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

end Sharp.Step15.Projection
