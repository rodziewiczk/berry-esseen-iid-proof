module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2254 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6129479/5000000), (3946927/2500000), (33142271/10000000)⟩],
    .empty⟩

theorem checked2254 : row2254.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row2255 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1529863/1250000), (3938139/2500000), (33000169/10000000)⟩],
    .empty⟩

theorem checked2255 : row2255.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row2256 : ProjectionRecord :=
  ⟨.defect,
    [⟨(610863/500000), (7828499/5000000), (8213863/2500000)⟩],
    .empty⟩

theorem checked2256 : row2256.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row2257 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6081187/5000000), (15506151/10000000), (8170199/2500000)⟩],
    .empty⟩

theorem checked2257 : row2257.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row2258 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12137609/10000000), (61553/40000), (16265519/5000000)⟩],
    .empty⟩

theorem checked2258 : row2258.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row2259 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12091949/10000000), (3812633/2500000), (4045263/1250000)⟩],
    .empty⟩

theorem checked2259 : row2259.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row2260 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6032071/5000000), (7566479/5000000), (3220747/1000000)⟩],
    .empty⟩

theorem checked2260 : row2260.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row2261 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12015659/10000000), (3748963/2500000), (6406787/2000000)⟩],
    .empty⟩

theorem checked2261 : row2261.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row2262 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2396979/2000000), (7439327/5000000), (31874603/10000000)⟩],
    .empty⟩

theorem checked2262 : row2262.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row2263 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11922737/10000000), (14731017/10000000), (31687229/10000000)⟩],
    .empty⟩

theorem checked2263 : row2263.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row2264 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2377821/2000000), (14614273/10000000), (3940423/1250000)⟩],
    .empty⟩

theorem checked2264 : row2264.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row2265 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2366287/2000000), (14478543/10000000), (7833029/2500000)⟩],
    .empty⟩

theorem checked2265 : row2265.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row2266 : ProjectionRecord :=
  ⟨.defect,
    [⟨(73031/62500), (573333/400000), (30944477/10000000)⟩],
    .empty⟩

theorem checked2266 : row2266.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row2267 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2313153/2000000), (14217359/10000000), (15288953/5000000)⟩],
    .empty⟩

theorem checked2267 : row2267.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed161 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2254, checked2254⟩
  | ⟨1, _⟩ => ⟨row2255, checked2255⟩
  | ⟨2, _⟩ => ⟨row2256, checked2256⟩
  | ⟨3, _⟩ => ⟨row2257, checked2257⟩
  | ⟨4, _⟩ => ⟨row2258, checked2258⟩
  | ⟨5, _⟩ => ⟨row2259, checked2259⟩
  | ⟨6, _⟩ => ⟨row2260, checked2260⟩
  | ⟨7, _⟩ => ⟨row2261, checked2261⟩
  | ⟨8, _⟩ => ⟨row2262, checked2262⟩
  | ⟨9, _⟩ => ⟨row2263, checked2263⟩
  | ⟨10, _⟩ => ⟨row2264, checked2264⟩
  | ⟨11, _⟩ => ⟨row2265, checked2265⟩
  | ⟨12, _⟩ => ⟨row2266, checked2266⟩
  | ⟨13, _⟩ => ⟨row2267, checked2267⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
