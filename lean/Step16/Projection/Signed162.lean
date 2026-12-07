module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2268 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6712179/5000000), (16403851/10000000), (32197377/10000000)⟩],
    .empty⟩

theorem checked2268 : row2268.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row2269 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13404651/10000000), (16321399/10000000), (8008469/2500000)⟩],
    .empty⟩

theorem checked2269 : row2269.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row2270 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6669987/5000000), (4027859/2500000), (31833479/10000000)⟩],
    .empty⟩

theorem checked2270 : row2270.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row2271 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13314403/10000000), (15942131/10000000), (1266453/400000)⟩],
    .empty⟩

theorem checked2271 : row2271.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row2272 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13260631/10000000), (15751841/10000000), (629309/200000)⟩],
    .empty⟩

theorem checked2272 : row2272.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row2273 : ProjectionRecord :=
  ⟨.defect,
    [⟨(264587/200000), (15589849/10000000), (15642503/5000000)⟩],
    .empty⟩

theorem checked2273 : row2273.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row2274 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6577527/5000000), (15391487/10000000), (7767413/2500000)⟩],
    .empty⟩

theorem checked2274 : row2274.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row2275 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3273347/2500000), (38019/25000), (30862253/10000000)⟩],
    .empty⟩

theorem checked2275 : row2275.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row2276 : ProjectionRecord :=
  ⟨.defect,
    [⟨(815867/625000), (15046753/10000000), (245361/80000)⟩],
    .empty⟩

theorem checked2276 : row2276.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row2277 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12987093/10000000), (14863983/10000000), (15227707/5000000)⟩],
    .empty⟩

theorem checked2277 : row2277.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row2278 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6452053/5000000), (3667351/2500000), (30226673/10000000)⟩],
    .empty⟩

theorem checked2278 : row2278.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row2279 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12856789/10000000), (7254973/5000000), (1876479/625000)⟩],
    .empty⟩

theorem checked2279 : row2279.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row2280 : ProjectionRecord :=
  ⟨.defect,
    [⟨(254259/200000), (3582299/2500000), (237197/80000)⟩],
    .empty⟩

theorem checked2280 : row2280.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row2281 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6251567/5000000), (883621/625000), (14575409/5000000)⟩],
    .empty⟩

theorem checked2281 : row2281.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed162 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[2]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2268, checked2268⟩
  | ⟨1, _⟩ => ⟨row2269, checked2269⟩
  | ⟨2, _⟩ => ⟨row2270, checked2270⟩
  | ⟨3, _⟩ => ⟨row2271, checked2271⟩
  | ⟨4, _⟩ => ⟨row2272, checked2272⟩
  | ⟨5, _⟩ => ⟨row2273, checked2273⟩
  | ⟨6, _⟩ => ⟨row2274, checked2274⟩
  | ⟨7, _⟩ => ⟨row2275, checked2275⟩
  | ⟨8, _⟩ => ⟨row2276, checked2276⟩
  | ⟨9, _⟩ => ⟨row2277, checked2277⟩
  | ⟨10, _⟩ => ⟨row2278, checked2278⟩
  | ⟨11, _⟩ => ⟨row2279, checked2279⟩
  | ⟨12, _⟩ => ⟨row2280, checked2280⟩
  | ⟨13, _⟩ => ⟨row2281, checked2281⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
