module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4648 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1026333/1000000), (20904379/10000000), (1025179/400000)⟩],
    .empty⟩

theorem checked4648 : row4648.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row4649 : ProjectionRecord :=
  ⟨.defect,
    [⟨(523931/500000), (20363093/10000000), (25782639/10000000)⟩],
    .empty⟩

theorem checked4649 : row4649.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row4650 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2127891/2000000), (2470679/1250000), (12921901/5000000)⟩],
    .empty⟩

theorem checked4650 : row4650.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row4651 : ProjectionRecord :=
  ⟨.defect,
    [⟨(269327/250000), (3831933/2000000), (25840583/10000000)⟩],
    .empty⟩

theorem checked4651 : row4651.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row4652 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2719547/2500000), (18547289/10000000), (25776381/10000000)⟩],
    .empty⟩

theorem checked4652 : row4652.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row4653 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1369239/1250000), (1792977/1000000), (6413627/2500000)⟩],
    .empty⟩

theorem checked4653 : row4653.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row4654 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2194147/2000000), (3456531/2000000), (12728219/5000000)⟩],
    .empty⟩

theorem checked4654 : row4654.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row4655 : ProjectionRecord :=
  ⟨.defect,
    [⟨(171169/156250), (16630877/10000000), (1575339/625000)⟩],
    .empty⟩

theorem checked4655 : row4655.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row4656 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10912319/10000000), (3997749/2500000), (4981753/2000000)⟩],
    .empty⟩

theorem checked4656 : row4656.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row4657 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10838067/10000000), (15360823/10000000), (1535313/625000)⟩],
    .empty⟩

theorem checked4657 : row4657.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row4658 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5369207/5000000), (14740377/10000000), (4836221/2000000)⟩],
    .empty⟩

theorem checked4658 : row4658.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row4659 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2671487/2500000), (14238049/10000000), (23970789/10000000)⟩],
    .empty⟩

theorem checked4659 : row4659.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row4660 : ProjectionRecord :=
  ⟨.defect,
    [⟨(106557/100000), (1727577/1250000), (2993099/1250000)⟩],
    .empty⟩

theorem checked4660 : row4660.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row4661 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2081517/2000000), (2677809/2000000), (2348931/1000000)⟩],
    .empty⟩

theorem checked4661 : row4661.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed332 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4648, checked4648⟩
  | ⟨1, _⟩ => ⟨row4649, checked4649⟩
  | ⟨2, _⟩ => ⟨row4650, checked4650⟩
  | ⟨3, _⟩ => ⟨row4651, checked4651⟩
  | ⟨4, _⟩ => ⟨row4652, checked4652⟩
  | ⟨5, _⟩ => ⟨row4653, checked4653⟩
  | ⟨6, _⟩ => ⟨row4654, checked4654⟩
  | ⟨7, _⟩ => ⟨row4655, checked4655⟩
  | ⟨8, _⟩ => ⟨row4656, checked4656⟩
  | ⟨9, _⟩ => ⟨row4657, checked4657⟩
  | ⟨10, _⟩ => ⟨row4658, checked4658⟩
  | ⟨11, _⟩ => ⟨row4659, checked4659⟩
  | ⟨12, _⟩ => ⟨row4660, checked4660⟩
  | ⟨13, _⟩ => ⟨row4661, checked4661⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
