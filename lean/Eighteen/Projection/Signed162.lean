module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2268 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5847013/5000000), (16151589/10000000), (31979987/10000000)⟩],
    .empty⟩

theorem checked2268 : row2268.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row2269 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11677317/10000000), (4018197/2500000), (15909961/5000000)⟩],
    .empty⟩

theorem checked2269 : row2269.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row2270 : ProjectionRecord :=
  ⟨.defect,
    [⟨(145309/125000), (15870493/10000000), (31626151/10000000)⟩],
    .empty⟩

theorem checked2270 : row2270.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row2271 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1450347/1250000), (15709359/10000000), (15728609/5000000)⟩],
    .empty⟩

theorem checked2271 : row2271.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row2272 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2311709/2000000), (15529801/10000000), (1250669/400000)⟩],
    .empty⟩

theorem checked2272 : row2272.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row2273 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11499831/10000000), (958629/625000), (15530817/5000000)⟩],
    .empty⟩

theorem checked2273 : row2273.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row2274 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5735149/5000000), (15179601/10000000), (1930009/625000)⟩],
    .empty⟩

theorem checked2274 : row2274.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row2275 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11418949/10000000), (15001303/10000000), (30677767/10000000)⟩],
    .empty⟩

theorem checked2275 : row2275.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row2276 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11384553/10000000), (14843397/10000000), (30488357/10000000)⟩],
    .empty⟩

theorem checked2276 : row2276.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row2277 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5664301/5000000), (14665997/10000000), (30278449/10000000)⟩],
    .empty⟩

theorem checked2277 : row2277.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row2278 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11259567/10000000), (3619483/2500000), (3005549/1000000)⟩],
    .empty⟩

theorem checked2278 : row2278.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row2279 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2804551/2500000), (7160577/5000000), (14927461/5000000)⟩],
    .empty⟩

theorem checked2279 : row2279.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row2280 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1109141/1000000), (282909/200000), (1179163/400000)⟩],
    .empty⟩

theorem checked2280 : row2280.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row2281 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10911121/10000000), (13960421/10000000), (28988059/10000000)⟩],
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

end Sharp.Eighteen.Projection
