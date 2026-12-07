module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row644 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2652967/10000000), (12954953/10000000), (5804913/5000000)⟩],
    .empty⟩

theorem checked644 : row644.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row645 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2639293/10000000), (12872261/10000000), (11663597/10000000)⟩],
    .empty⟩

theorem checked645 : row645.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row646 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2610177/10000000), (1588323/1250000), (2342567/2000000)⟩],
    .empty⟩

theorem checked646 : row646.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row647 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2581023/10000000), (6270201/5000000), (11757541/10000000)⟩],
    .empty⟩

theorem checked647 : row647.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row648 : ProjectionRecord :=
  ⟨.defect,
    [⟨(637963/2500000), (1546719/1250000), (294943/250000)⟩],
    .empty⟩

theorem checked648 : row648.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row649 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1261343/5000000), (3051667/2500000), (5916691/5000000)⟩],
    .empty⟩

theorem checked649 : row649.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row650 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2493543/10000000), (3009797/2500000), (5932269/5000000)⟩],
    .empty⟩

theorem checked650 : row650.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row651 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2474543/10000000), (237427/200000), (2972801/2500000)⟩],
    .empty⟩

theorem checked651 : row651.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row652 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2478357/10000000), (1170319/1000000), (11913401/10000000)⟩],
    .empty⟩

theorem checked652 : row652.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row653 : ProjectionRecord :=
  ⟨.defect,
    [⟨(248147/1000000), (11534747/10000000), (238623/200000)⟩],
    .empty⟩

theorem checked653 : row653.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row654 : ProjectionRecord :=
  ⟨.defect,
    [⟨(497307/2000000), (5686829/5000000), (11949181/10000000)⟩],
    .empty⟩

theorem checked654 : row654.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row655 : ProjectionRecord :=
  ⟨.defect,
    [⟨(250829/1000000), (1408753/1250000), (2404827/2000000)⟩],
    .empty⟩

theorem checked655 : row655.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row656 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(253059/1000000), (11180483/10000000), (12113621/10000000)⟩],
    .empty⟩

theorem checked656 : row656.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row657 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2537227/10000000), (11091459/10000000), (378683/312500)⟩],
    .empty⟩

theorem checked657 : row657.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed046 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[14]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row644, checked644⟩
  | ⟨1, _⟩ => ⟨row645, checked645⟩
  | ⟨2, _⟩ => ⟨row646, checked646⟩
  | ⟨3, _⟩ => ⟨row647, checked647⟩
  | ⟨4, _⟩ => ⟨row648, checked648⟩
  | ⟨5, _⟩ => ⟨row649, checked649⟩
  | ⟨6, _⟩ => ⟨row650, checked650⟩
  | ⟨7, _⟩ => ⟨row651, checked651⟩
  | ⟨8, _⟩ => ⟨row652, checked652⟩
  | ⟨9, _⟩ => ⟨row653, checked653⟩
  | ⟨10, _⟩ => ⟨row654, checked654⟩
  | ⟨11, _⟩ => ⟨row655, checked655⟩
  | ⟨12, _⟩ => ⟨row656, checked656⟩
  | ⟨13, _⟩ => ⟨row657, checked657⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
