module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4046 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20680681/10000000), (8985157/5000000), (42604049/10000000)⟩],
    .empty⟩

theorem checked4046 : row4046.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row4047 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20574943/10000000), (891921/500000), (338047/80000)⟩],
    .empty⟩

theorem checked4047 : row4047.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row4048 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20494229/10000000), (3532223/2000000), (2620199/625000)⟩],
    .empty⟩

theorem checked4048 : row4048.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row4049 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20378543/10000000), (17459339/10000000), (41567863/10000000)⟩],
    .empty⟩

theorem checked4049 : row4049.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row4050 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20261257/10000000), (8629787/5000000), (20605587/5000000)⟩],
    .empty⟩

theorem checked4050 : row4050.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row4051 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20138523/10000000), (8529377/5000000), (40850703/10000000)⟩],
    .empty⟩

theorem checked4051 : row4051.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row4052 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1000709/500000), (16859859/10000000), (40488911/10000000)⟩],
    .empty⟩

theorem checked4052 : row4052.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row4053 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9943229/5000000), (833073/500000), (40124697/10000000)⟩],
    .empty⟩

theorem checked4053 : row4053.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row4054 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19753771/10000000), (4115571/2500000), (39757081/10000000)⟩],
    .empty⟩

theorem checked4054 : row4054.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row4055 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19619599/10000000), (3253/2000), (19694141/5000000)⟩],
    .empty⟩

theorem checked4055 : row4055.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row4056 : ProjectionRecord :=
  ⟨.defect,
    [⟨(152194/78125), (3213431/2000000), (39016351/10000000)⟩],
    .empty⟩

theorem checked4056 : row4056.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row4057 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9656911/5000000), (7925259/5000000), (38626347/10000000)⟩],
    .empty⟩

theorem checked4057 : row4057.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row4058 : ProjectionRecord :=
  ⟨.defect,
    [⟨(592507/312500), (15654389/10000000), (37893227/10000000)⟩],
    .empty⟩

theorem checked4058 : row4058.check Seed.band09.val.rho (Seed.band09.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row4059 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9301277/5000000), (7730027/5000000), (2321783/625000)⟩],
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

end Sharp.Seventeen.Projection
