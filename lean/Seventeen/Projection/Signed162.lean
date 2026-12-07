module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2268 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3122349/2500000), (4062697/2500000), (32063171/10000000)⟩],
    .empty⟩

theorem checked2268 : row2268.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row2269 : ProjectionRecord :=
  ⟨.defect,
    [⟨(623593/500000), (3234323/2000000), (7975713/2500000)⟩],
    .empty⟩

theorem checked2269 : row2269.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row2270 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12414309/10000000), (7983539/5000000), (31707289/10000000)⟩],
    .empty⟩

theorem checked2270 : row2270.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row2271 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6195609/5000000), (15801753/10000000), (15769061/5000000)⟩],
    .empty⟩

theorem checked2271 : row2271.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row2272 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3085793/2500000), (15620621/10000000), (15673179/5000000)⟩],
    .empty⟩

theorem checked2272 : row2272.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row2273 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12279133/10000000), (7713369/5000000), (7784877/2500000)⟩],
    .empty⟩

theorem checked2273 : row2273.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row2274 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12247989/10000000), (7633957/5000000), (7739453/2500000)⟩],
    .empty⟩

theorem checked2274 : row2274.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row2275 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12192421/10000000), (603523/400000), (1537711/500000)⟩],
    .empty⟩

theorem checked2275 : row2275.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row2276 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2431223/2000000), (2985961/2000000), (30564619/10000000)⟩],
    .empty⟩

theorem checked2276 : row2276.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row2277 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12095677/10000000), (14750881/10000000), (7588381/2500000)⟩],
    .empty⟩

theorem checked2277 : row2277.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row2278 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6010353/5000000), (7280349/5000000), (30128871/10000000)⟩],
    .empty⟩

theorem checked2278 : row2278.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row2279 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11977/10000), (7201777/5000000), (14964067/5000000)⟩],
    .empty⟩

theorem checked2279 : row2279.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row2280 : ProjectionRecord :=
  ⟨.defect,
    [⟨(185023/156250), (3556589/2500000), (7387833/2500000)⟩],
    .empty⟩

theorem checked2280 : row2280.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row2281 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2912137/2500000), (1754903/1250000), (29058951/10000000)⟩],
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

end Sharp.Seventeen.Projection
