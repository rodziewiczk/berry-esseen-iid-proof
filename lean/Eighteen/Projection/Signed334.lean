module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4676 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8224641/10000000), (19897003/10000000), (21727641/10000000)⟩],
    .empty⟩

theorem checked4676 : row4676.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row4677 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1696243/2000000), (158453/80000), (2208053/1000000)⟩],
    .empty⟩

theorem checked4677 : row4677.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row4678 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8663699/10000000), (9614903/5000000), (22309947/10000000)⟩],
    .empty⟩

theorem checked4678 : row4678.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row4679 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8856123/10000000), (18670659/10000000), (224959/100000)⟩],
    .empty⟩

theorem checked4679 : row4679.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row4680 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9022487/10000000), (3619913/2000000), (22611861/10000000)⟩],
    .empty⟩

theorem checked4680 : row4680.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row4681 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9134749/10000000), (17494157/10000000), (22639871/10000000)⟩],
    .empty⟩

theorem checked4681 : row4681.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row4682 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1152513/1250000), (4220601/2500000), (565177/250000)⟩],
    .empty⟩

theorem checked4682 : row4682.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row4683 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9277613/10000000), (16265837/10000000), (11258241/5000000)⟩],
    .empty⟩

theorem checked4683 : row4683.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row4684 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9280581/10000000), (1954261/1250000), (22351001/10000000)⟩],
    .empty⟩

theorem checked4684 : row4684.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row4685 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9393881/10000000), (15222099/10000000), (22424949/10000000)⟩],
    .empty⟩

theorem checked4685 : row4685.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row4686 : ProjectionRecord :=
  ⟨.defect,
    [⟨(296331/312500), (14857769/10000000), (22606291/10000000)⟩],
    .empty⟩

theorem checked4686 : row4686.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row4687 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9546551/10000000), (14472599/10000000), (22733049/10000000)⟩],
    .empty⟩

theorem checked4687 : row4687.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row4688 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9582419/10000000), (7033061/5000000), (11401447/5000000)⟩],
    .empty⟩

theorem checked4688 : row4688.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row4689 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9349273/10000000), (2722619/2000000), (22359733/10000000)⟩],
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

end Sharp.Eighteen.Projection
