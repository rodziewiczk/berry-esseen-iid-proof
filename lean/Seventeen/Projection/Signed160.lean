module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2240 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6833687/5000000), (15459363/10000000), (429143/125000)⟩],
    .empty⟩

theorem checked2240 : row2240.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row2241 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6825677/5000000), (15439401/10000000), (8558501/2500000)⟩],
    .empty⟩

theorem checked2241 : row2241.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row2242 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6817349/5000000), (963641/625000), (6827131/2000000)⟩],
    .empty⟩

theorem checked2242 : row2242.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row2243 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13595793/10000000), (7678871/5000000), (34019027/10000000)⟩],
    .empty⟩

theorem checked2243 : row2243.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row2244 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13577881/10000000), (15285111/10000000), (33918899/10000000)⟩],
    .empty⟩

theorem checked2244 : row2244.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row2245 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13559349/10000000), (3042509/2000000), (3381789/1000000)⟩],
    .empty⟩

theorem checked2245 : row2245.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row2246 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6770101/5000000), (7570023/5000000), (3371601/1000000)⟩],
    .empty⟩

theorem checked2246 : row2246.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row2247 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6743381/5000000), (15035433/10000000), (16793133/5000000)⟩],
    .empty⟩

theorem checked2247 : row2247.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row2248 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13466401/10000000), (14963133/10000000), (33482699/10000000)⟩],
    .empty⟩

theorem checked2248 : row2248.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row2249 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6722721/5000000), (14890909/10000000), (33378291/10000000)⟩],
    .empty⟩

theorem checked2249 : row2249.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row2250 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3343937/2500000), (1849821/1250000), (33196547/10000000)⟩],
    .empty⟩

theorem checked2250 : row2250.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row2251 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6650327/5000000), (14726539/10000000), (16486551/5000000)⟩],
    .empty⟩

theorem checked2251 : row2251.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row2252 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6612489/5000000), (2930919/2000000), (16374179/5000000)⟩],
    .empty⟩

theorem checked2252 : row2252.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row2253 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13116639/10000000), (3638081/2500000), (16248207/5000000)⟩],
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

end Sharp.Seventeen.Projection
