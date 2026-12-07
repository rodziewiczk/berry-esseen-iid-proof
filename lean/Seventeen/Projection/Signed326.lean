module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4564 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8844313/5000000), (2107719/1000000), (2300059/625000)⟩],
    .empty⟩

theorem checked4564 : row4564.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row4565 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17652487/10000000), (20544509/10000000), (4545359/1250000)⟩],
    .empty⟩

theorem checked4565 : row4565.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row4566 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17594809/10000000), (20013661/10000000), (17949129/5000000)⟩],
    .empty⟩

theorem checked4566 : row4566.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row4567 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8756007/5000000), (1948193/1000000), (7081229/2000000)⟩],
    .empty⟩

theorem checked4567 : row4567.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row4568 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4342171/2500000), (1892103/1000000), (8716327/2500000)⟩],
    .empty⟩

theorem checked4568 : row4568.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row4569 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2150359/1250000), (4590457/2500000), (34301181/10000000)⟩],
    .empty⟩

theorem checked4569 : row4569.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row4570 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17049881/10000000), (8916193/5000000), (8434211/2500000)⟩],
    .empty⟩

theorem checked4570 : row4570.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row4571 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16840969/10000000), (4323081/2500000), (8282441/2500000)⟩],
    .empty⟩

theorem checked4571 : row4571.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row4572 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16612419/10000000), (4189857/2500000), (3250349/1000000)⟩],
    .empty⟩

theorem checked4572 : row4572.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row4573 : ProjectionRecord :=
  ⟨.defect,
    [⟨(127854/78125), (4057491/2500000), (6371851/2000000)⟩],
    .empty⟩

theorem checked4573 : row4573.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row4574 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4017857/2500000), (1568233/1000000), (31179879/10000000)⟩],
    .empty⟩

theorem checked4574 : row4574.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row4575 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15791177/10000000), (15162053/10000000), (30503521/10000000)⟩],
    .empty⟩

theorem checked4575 : row4575.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row4576 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15368409/10000000), (14625887/10000000), (14812479/5000000)⟩],
    .empty⟩

theorem checked4576 : row4576.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row4577 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14641157/10000000), (14117253/10000000), (7045497/2500000)⟩],
    .empty⟩

theorem checked4577 : row4577.check Seed.band10.val.rho (Seed.band10.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed326 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4564, checked4564⟩
  | ⟨1, _⟩ => ⟨row4565, checked4565⟩
  | ⟨2, _⟩ => ⟨row4566, checked4566⟩
  | ⟨3, _⟩ => ⟨row4567, checked4567⟩
  | ⟨4, _⟩ => ⟨row4568, checked4568⟩
  | ⟨5, _⟩ => ⟨row4569, checked4569⟩
  | ⟨6, _⟩ => ⟨row4570, checked4570⟩
  | ⟨7, _⟩ => ⟨row4571, checked4571⟩
  | ⟨8, _⟩ => ⟨row4572, checked4572⟩
  | ⟨9, _⟩ => ⟨row4573, checked4573⟩
  | ⟨10, _⟩ => ⟨row4574, checked4574⟩
  | ⟨11, _⟩ => ⟨row4575, checked4575⟩
  | ⟨12, _⟩ => ⟨row4576, checked4576⟩
  | ⟨13, _⟩ => ⟨row4577, checked4577⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
