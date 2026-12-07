module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4592 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15382803/10000000), (10654287/5000000), (1034193/312500)⟩],
    .empty⟩

theorem checked4592 : row4592.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row4593 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1933109/1250000), (2075519/1000000), (32841969/10000000)⟩],
    .empty⟩

theorem checked4593 : row4593.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row4594 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15478717/10000000), (10083119/5000000), (32519587/10000000)⟩],
    .empty⟩

theorem checked4594 : row4594.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row4595 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1546651/1000000), (19577613/10000000), (16079247/5000000)⟩],
    .empty⟩

theorem checked4595 : row4595.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row4596 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15424469/10000000), (1186681/625000), (31758401/10000000)⟩],
    .empty⟩

theorem checked4596 : row4596.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row4597 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15317057/10000000), (18365869/10000000), (15649077/5000000)⟩],
    .empty⟩

theorem checked4597 : row4597.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row4598 : ProjectionRecord :=
  ⟨.defect,
    [⟨(380353/250000), (17771571/10000000), (30825253/10000000)⟩],
    .empty⟩

theorem checked4598 : row4598.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row4599 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3011107/2000000), (17158891/10000000), (15151033/5000000)⟩],
    .empty⟩

theorem checked4599 : row4599.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row4600 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1858517/1250000), (16563547/10000000), (7436847/2500000)⟩],
    .empty⟩

theorem checked4600 : row4600.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row4601 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7328277/5000000), (3194237/2000000), (14582653/5000000)⟩],
    .empty⟩

theorem checked4601 : row4601.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row4602 : ProjectionRecord :=
  ⟨.defect,
    [⟨(901381/625000), (15382741/10000000), (7139397/2500000)⟩],
    .empty⟩

theorem checked4602 : row4602.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row4603 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7083091/5000000), (14799157/10000000), (5585187/2000000)⟩],
    .empty⟩

theorem checked4603 : row4603.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row4604 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1732681/1250000), (14199189/10000000), (2725343/1000000)⟩],
    .empty⟩

theorem checked4604 : row4604.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row4605 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13166733/10000000), (6814287/5000000), (25862109/10000000)⟩],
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

end Sharp.Seventeen.Projection
