module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4676 : ProjectionRecord :=
  ⟨.defect,
    [⟨(554449/625000), (5010547/2500000), (2733437/1250000)⟩],
    .empty⟩

theorem checked4676 : row4676.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row4677 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1143393/1250000), (19952849/10000000), (2777497/1250000)⟩],
    .empty⟩

theorem checked4677 : row4677.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row4678 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9340657/10000000), (19375367/10000000), (22446303/10000000)⟩],
    .empty⟩

theorem checked4678 : row4678.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row4679 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9547331/10000000), (18817611/10000000), (22631269/10000000)⟩],
    .empty⟩

theorem checked4679 : row4679.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row4680 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9725803/10000000), (18247459/10000000), (2274597/1000000)⟩],
    .empty⟩

theorem checked4680 : row4680.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row4681 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1230613/1250000), (17641557/10000000), (22771543/10000000)⟩],
    .empty⟩

theorem checked4681 : row4681.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row4682 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2483867/2500000), (17029349/10000000), (11368267/5000000)⟩],
    .empty⟩

theorem checked4682 : row4682.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row4683 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9996491/10000000), (8206177/5000000), (11321961/5000000)⟩],
    .empty⟩

theorem checked4683 : row4683.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row4684 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9997669/10000000), (15774799/10000000), (22475319/10000000)⟩],
    .empty⟩

theorem checked4684 : row4684.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row4685 : ProjectionRecord :=
  ⟨.defect,
    [⟨(79048/78125), (3072377/2000000), (4509611/2000000)⟩],
    .empty⟩

theorem checked4685 : row4685.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row4686 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10209813/10000000), (3749071/2500000), (5681761/2500000)⟩],
    .empty⟩

theorem checked4686 : row4686.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row4687 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5137917/5000000), (456571/312500), (22852019/10000000)⟩],
    .empty⟩

theorem checked4687 : row4687.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row4688 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2062413/2000000), (2840577/2000000), (22920223/10000000)⟩],
    .empty⟩

theorem checked4688 : row4688.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row4689 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5030271/5000000), (214797/156250), (449503/200000)⟩],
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

end Sharp.Seventeen.Projection
