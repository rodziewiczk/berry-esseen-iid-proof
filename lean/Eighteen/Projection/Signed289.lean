module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4046 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3876637/2000000), (4464367/2500000), (21255597/5000000)⟩],
    .empty⟩

theorem checked4046 : row4046.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row4047 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19284607/10000000), (553981/312500), (21082147/5000000)⟩],
    .empty⟩

theorem checked4047 : row4047.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row4048 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19207967/10000000), (17550633/10000000), (1673271/400000)⟩],
    .empty⟩

theorem checked4048 : row4048.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row4049 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3820083/2000000), (4337759/2500000), (41477969/10000000)⟩],
    .empty⟩

theorem checked4049 : row4049.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row4050 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18990937/10000000), (2144137/1250000), (16449/4000)⟩],
    .empty⟩

theorem checked4050 : row4050.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row4051 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4719173/2500000), (1695439/1000000), (20381741/5000000)⟩],
    .empty⟩

theorem checked4051 : row4051.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row4052 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3752109/2000000), (16757281/10000000), (4040287/1000000)⟩],
    .empty⟩

theorem checked4052 : row4052.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row4053 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3728241/2000000), (16560647/10000000), (20019909/5000000)⟩],
    .empty⟩

theorem checked4053 : row4053.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row4054 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2314691/1250000), (8181753/5000000), (1983679/500000)⟩],
    .empty⟩

theorem checked4054 : row4054.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row4055 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9196047/5000000), (8083977/5000000), (9826477/2500000)⟩],
    .empty⟩

theorem checked4055 : row4055.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row4056 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2282831/1250000), (3194417/2000000), (19467651/5000000)⟩],
    .empty⟩

theorem checked4056 : row4056.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row4057 : ProjectionRecord :=
  ⟨.defect,
    [⟨(565867/312500), (15758311/10000000), (19273687/5000000)⟩],
    .empty⟩

theorem checked4057 : row4057.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row4058 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1110971/625000), (15564089/10000000), (37815123/10000000)⟩],
    .empty⟩

theorem checked4058 : row4058.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row4059 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8719599/5000000), (15371403/10000000), (1158471/312500)⟩],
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

end Sharp.Eighteen.Projection
