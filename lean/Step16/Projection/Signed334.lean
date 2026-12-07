module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4676 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9631303/10000000), (10106509/5000000), (5508041/2500000)⟩],
    .empty⟩

theorem checked4676 : row4676.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row4677 : ProjectionRecord :=
  ⟨.defect,
    [⟨(620613/625000), (20124779/10000000), (5596019/2500000)⟩],
    .empty⟩

theorem checked4677 : row4677.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row4678 : ProjectionRecord :=
  ⟨.defect,
    [⟨(405431/400000), (3909299/2000000), (5651699/2500000)⟩],
    .empty⟩

theorem checked4678 : row4678.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row4679 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2071803/2000000), (3798059/2000000), (22790579/10000000)⟩],
    .empty⟩

theorem checked4679 : row4679.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row4680 : ProjectionRecord :=
  ⟨.defect,
    [⟨(659469/625000), (3684233/2000000), (2862971/1250000)⟩],
    .empty⟩

theorem checked4680 : row4680.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row4681 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2669583/2500000), (890733/500000), (22926499/10000000)⟩],
    .empty⟩

theorem checked4681 : row4681.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row4682 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5387391/5000000), (17201897/10000000), (22888901/10000000)⟩],
    .empty⟩

theorem checked4682 : row4682.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row4683 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10839777/10000000), (16584379/10000000), (22793941/10000000)⟩],
    .empty⟩

theorem checked4683 : row4683.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row4684 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5419299/5000000), (15944647/10000000), (2262173/1000000)⟩],
    .empty⟩

theorem checked4684 : row4684.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row4685 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10967217/10000000), (15526113/10000000), (5673261/2500000)⟩],
    .empty⟩

theorem checked4685 : row4685.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row4686 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11061779/10000000), (15159053/10000000), (357333/156250)⟩],
    .empty⟩

theorem checked4686 : row4686.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row4687 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11129817/10000000), (7386049/5000000), (11496121/5000000)⟩,
     ⟨(1232599/2000000), (8245811/10000000), (6328851/5000000)⟩],
    .empty⟩

theorem checked4687 : row4687.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row4688 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5583073/5000000), (14363691/10000000), (23058567/10000000)⟩],
    .empty⟩

theorem checked4688 : row4688.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row4689 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5446553/5000000), (6952283/5000000), (2261131/1000000)⟩],
    .empty⟩

theorem checked4689 : row4689.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed334 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[14]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4676, checked4676⟩
  | ⟨1, _⟩ => ⟨row4677, checked4677⟩
  | ⟨2, _⟩ => ⟨row4678, checked4678⟩
  | ⟨3, _⟩ => ⟨row4679, checked4679⟩
  | ⟨4, _⟩ => ⟨row4680, checked4680⟩
  | ⟨5, _⟩ => ⟨row4681, checked4681⟩
  | ⟨6, _⟩ => ⟨row4682, checked4682⟩
  | ⟨7, _⟩ => ⟨row4683, checked4683⟩
  | ⟨8, _⟩ => ⟨row4684, checked4684⟩
  | ⟨9, _⟩ => ⟨row4685, checked4685⟩
  | ⟨10, _⟩ => ⟨row4686, checked4686⟩
  | ⟨11, _⟩ => ⟨row4687, checked4687⟩
  | ⟨12, _⟩ => ⟨row4688, checked4688⟩
  | ⟨13, _⟩ => ⟨row4689, checked4689⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
