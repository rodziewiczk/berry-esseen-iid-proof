module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4592 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7174989/5000000), (10578127/5000000), (32966373/10000000)⟩],
    .empty⟩

theorem checked4592 : row4592.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row4593 : ProjectionRecord :=
  ⟨.defect,
    [⟨(36067/25000), (20604083/10000000), (32715859/10000000)⟩],
    .empty⟩

theorem checked4593 : row4593.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row4594 : ProjectionRecord :=
  ⟨.defect,
    [⟨(23107/16000), (20018371/10000000), (4049597/1250000)⟩],
    .empty⟩

theorem checked4594 : row4594.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row4595 : ProjectionRecord :=
  ⟨.defect,
    [⟨(901983/625000), (4858099/2500000), (16019183/5000000)⟩],
    .empty⟩

theorem checked4595 : row4595.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row4596 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7196719/5000000), (9422143/5000000), (15820401/5000000)⟩],
    .empty⟩

theorem checked4596 : row4596.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row4597 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14295999/10000000), (2278473/1250000), (487259/156250)⟩],
    .empty⟩

theorem checked4597 : row4597.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row4598 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2840169/2000000), (4409123/2500000), (15357147/5000000)⟩],
    .empty⟩

theorem checked4598 : row4598.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row4599 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1756813/1250000), (8516111/5000000), (15097201/5000000)⟩],
    .empty⟩

theorem checked4599 : row4599.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row4600 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13881497/10000000), (8220527/5000000), (7410807/2500000)⟩],
    .empty⟩

theorem checked4600 : row4600.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row4601 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3421407/2500000), (15852803/10000000), (29064487/10000000)⟩],
    .empty⟩

theorem checked4601 : row4601.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row4602 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6734069/5000000), (238569/156250), (28459963/10000000)⟩],
    .empty⟩

theorem checked4602 : row4602.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row4603 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1323037/1000000), (367221/250000), (13915683/5000000)⟩],
    .empty⟩

theorem checked4603 : row4603.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row4604 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6474087/5000000), (14094061/10000000), (27162853/10000000)⟩],
    .empty⟩

theorem checked4604 : row4604.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row4605 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12296553/10000000), (270547/200000), (12886543/5000000)⟩],
    .empty⟩

theorem checked4605 : row4605.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed328 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4592, checked4592⟩
  | ⟨1, _⟩ => ⟨row4593, checked4593⟩
  | ⟨2, _⟩ => ⟨row4594, checked4594⟩
  | ⟨3, _⟩ => ⟨row4595, checked4595⟩
  | ⟨4, _⟩ => ⟨row4596, checked4596⟩
  | ⟨5, _⟩ => ⟨row4597, checked4597⟩
  | ⟨6, _⟩ => ⟨row4598, checked4598⟩
  | ⟨7, _⟩ => ⟨row4599, checked4599⟩
  | ⟨8, _⟩ => ⟨row4600, checked4600⟩
  | ⟨9, _⟩ => ⟨row4601, checked4601⟩
  | ⟨10, _⟩ => ⟨row4602, checked4602⟩
  | ⟨11, _⟩ => ⟨row4603, checked4603⟩
  | ⟨12, _⟩ => ⟨row4604, checked4604⟩
  | ⟨13, _⟩ => ⟨row4605, checked4605⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
