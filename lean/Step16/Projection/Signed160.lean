module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2240 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14653027/10000000), (1945353/1250000), (17211031/5000000)⟩],
    .empty⟩

theorem checked2240 : row2240.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row2241 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14636109/10000000), (3885673/2500000), (17162259/5000000)⟩],
    .empty⟩

theorem checked2241 : row2241.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row2242 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7309257/5000000), (7760687/5000000), (34226063/10000000)⟩],
    .empty⟩

theorem checked2242 : row2242.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row2243 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3643909/2500000), (966207/625000), (34108161/10000000)⟩],
    .empty⟩

theorem checked2243 : row2243.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row2244 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14556703/10000000), (480827/312500), (34007933/10000000)⟩],
    .empty⟩

theorem checked2244 : row2244.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row2245 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14537109/10000000), (15313681/10000000), (4238353/1250000)⟩],
    .empty⟩

theorem checked2245 : row2245.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row2246 : ProjectionRecord :=
  ⟨.defect,
    [⟨(725843/500000), (3810241/2500000), (16902423/5000000)⟩],
    .empty⟩

theorem checked2246 : row2246.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row2247 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14457743/10000000), (7567069/5000000), (16836643/5000000)⟩],
    .empty⟩

theorem checked2247 : row2247.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row2248 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14436201/10000000), (7530811/5000000), (268557/80000)⟩],
    .empty⟩

theorem checked2248 : row2248.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row2249 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14414021/10000000), (14989181/10000000), (33465127/10000000)⟩],
    .empty⟩

theorem checked2249 : row2249.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row2250 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14338419/10000000), (7447651/5000000), (33282231/10000000)⟩],
    .empty⟩

theorem checked2250 : row2250.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row2251 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14258649/10000000), (7411529/5000000), (33058851/10000000)⟩],
    .empty⟩

theorem checked2251 : row2251.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row2252 : ProjectionRecord :=
  ⟨.defect,
    [⟨(886141/625000), (14750897/10000000), (256517/78125)⟩],
    .empty⟩

theorem checked2252 : row2252.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row2253 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14060749/10000000), (7323217/5000000), (6516117/2000000)⟩],
    .empty⟩

theorem checked2253 : row2253.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed160 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2240, checked2240⟩
  | ⟨1, _⟩ => ⟨row2241, checked2241⟩
  | ⟨2, _⟩ => ⟨row2242, checked2242⟩
  | ⟨3, _⟩ => ⟨row2243, checked2243⟩
  | ⟨4, _⟩ => ⟨row2244, checked2244⟩
  | ⟨5, _⟩ => ⟨row2245, checked2245⟩
  | ⟨6, _⟩ => ⟨row2246, checked2246⟩
  | ⟨7, _⟩ => ⟨row2247, checked2247⟩
  | ⟨8, _⟩ => ⟨row2248, checked2248⟩
  | ⟨9, _⟩ => ⟨row2249, checked2249⟩
  | ⟨10, _⟩ => ⟨row2250, checked2250⟩
  | ⟨11, _⟩ => ⟨row2251, checked2251⟩
  | ⟨12, _⟩ => ⟨row2252, checked2252⟩
  | ⟨13, _⟩ => ⟨row2253, checked2253⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
