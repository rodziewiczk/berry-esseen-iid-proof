module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4046 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2217167/1000000), (905203/500000), (4271419/1000000)⟩],
    .empty⟩

theorem checked4046 : row4046.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row4047 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22057623/10000000), (3594013/2000000), (21182269/5000000)⟩],
    .empty⟩

theorem checked4047 : row4047.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row4048 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4394477/2000000), (444803/250000), (42031641/10000000)⟩],
    .empty⟩

theorem checked4048 : row4048.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row4049 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21847177/10000000), (1099237/625000), (2083727/500000)⟩],
    .empty⟩

theorem checked4049 : row4049.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row4050 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21720853/10000000), (17385919/10000000), (10329109/2500000)⟩],
    .empty⟩

theorem checked4050 : row4050.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row4051 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21588199/10000000), (8591311/5000000), (40954257/10000000)⟩],
    .empty⟩

theorem checked4051 : row4051.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row4052 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1340899/625000), (16981663/10000000), (5073887/1250000)⟩],
    .empty⟩

theorem checked4052 : row4052.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row4053 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10658491/5000000), (16781219/10000000), (20112769/5000000)⟩],
    .empty⟩

theorem checked4053 : row4053.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row4054 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21173797/10000000), (8289829/5000000), (398563/100000)⟩],
    .empty⟩

theorem checked4054 : row4054.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row4055 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21029543/10000000), (16380371/10000000), (9871549/2500000)⟩],
    .empty⟩

theorem checked4055 : row4055.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row4056 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4175987/2000000), (16180207/10000000), (305568/78125)⟩],
    .empty⟩

theorem checked4056 : row4056.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row4057 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1293673/625000), (15960263/10000000), (38720297/10000000)⟩],
    .empty⟩

theorem checked4057 : row4057.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row4058 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5079947/2500000), (15761217/10000000), (9496399/2500000)⟩],
    .empty⟩

theorem checked4058 : row4058.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row4059 : ProjectionRecord :=
  ⟨.defect,
    [⟨(623087/312500), (972853/625000), (18620361/5000000)⟩],
    .empty⟩

theorem checked4059 : row4059.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed289 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4046, checked4046⟩
  | ⟨1, _⟩ => ⟨row4047, checked4047⟩
  | ⟨2, _⟩ => ⟨row4048, checked4048⟩
  | ⟨3, _⟩ => ⟨row4049, checked4049⟩
  | ⟨4, _⟩ => ⟨row4050, checked4050⟩
  | ⟨5, _⟩ => ⟨row4051, checked4051⟩
  | ⟨6, _⟩ => ⟨row4052, checked4052⟩
  | ⟨7, _⟩ => ⟨row4053, checked4053⟩
  | ⟨8, _⟩ => ⟨row4054, checked4054⟩
  | ⟨9, _⟩ => ⟨row4055, checked4055⟩
  | ⟨10, _⟩ => ⟨row4056, checked4056⟩
  | ⟨11, _⟩ => ⟨row4057, checked4057⟩
  | ⟨12, _⟩ => ⟨row4058, checked4058⟩
  | ⟨13, _⟩ => ⟨row4059, checked4059⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
