module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2324 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2322571/2000000), (8735061/5000000), (1707979/625000)⟩],
    .empty⟩

theorem checked2324 : row2324.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row2325 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11602071/10000000), (17183659/10000000), (1359191/500000)⟩],
    .empty⟩

theorem checked2325 : row2325.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row2326 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11613929/10000000), (8439777/5000000), (27049131/10000000)⟩],
    .empty⟩

theorem checked2326 : row2326.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row2327 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11567707/10000000), (1033093/625000), (1678849/625000)⟩],
    .empty⟩

theorem checked2327 : row2327.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row2328 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2890919/2500000), (16225881/10000000), (6674737/2500000)⟩],
    .empty⟩

theorem checked2328 : row2328.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row2329 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11521743/10000000), (7947607/5000000), (414063/156250)⟩],
    .empty⟩

theorem checked2329 : row2329.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row2330 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11472311/10000000), (15565531/10000000), (26288587/10000000)⟩],
    .empty⟩

theorem checked2330 : row2330.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row2331 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11397043/10000000), (761007/500000), (26051051/10000000)⟩],
    .empty⟩

theorem checked2331 : row2331.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row2332 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2272423/2000000), (746233/500000), (1291893/500000)⟩],
    .empty⟩

theorem checked2332 : row2332.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row2333 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5645291/5000000), (3652689/2500000), (25591031/10000000)⟩],
    .empty⟩

theorem checked2333 : row2333.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row2334 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11194987/10000000), (2856639/2000000), (1012817/400000)⟩,
     ⟨(7630567/10000000), (4814619/5000000), (3834713/2500000)⟩],
    .empty⟩

theorem checked2334 : row2334.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row2335 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2777413/2500000), (13972047/10000000), (12526067/5000000)⟩,
     ⟨(7594127/10000000), (9428069/10000000), (15193501/10000000)⟩],
    .empty⟩

theorem checked2335 : row2335.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row2336 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1101769/1000000), (3415627/2500000), (3096707/1250000)⟩,
     ⟨(7552399/10000000), (4613189/5000000), (3007567/2000000)⟩],
    .empty⟩

theorem checked2336 : row2336.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row2337 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2680287/2500000), (416907/312500), (4816839/2000000)⟩],
    .empty⟩

theorem checked2337 : row2337.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed166 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2324, checked2324⟩
  | ⟨1, _⟩ => ⟨row2325, checked2325⟩
  | ⟨2, _⟩ => ⟨row2326, checked2326⟩
  | ⟨3, _⟩ => ⟨row2327, checked2327⟩
  | ⟨4, _⟩ => ⟨row2328, checked2328⟩
  | ⟨5, _⟩ => ⟨row2329, checked2329⟩
  | ⟨6, _⟩ => ⟨row2330, checked2330⟩
  | ⟨7, _⟩ => ⟨row2331, checked2331⟩
  | ⟨8, _⟩ => ⟨row2332, checked2332⟩
  | ⟨9, _⟩ => ⟨row2333, checked2333⟩
  | ⟨10, _⟩ => ⟨row2334, checked2334⟩
  | ⟨11, _⟩ => ⟨row2335, checked2335⟩
  | ⟨12, _⟩ => ⟨row2336, checked2336⟩
  | ⟨13, _⟩ => ⟨row2337, checked2337⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
