module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row644 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3122807/10000000), (6586317/5000000), (591831/500000)⟩],
    .empty⟩

theorem checked644 : row644.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row645 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3107331/10000000), (3272417/2500000), (371539/312500)⟩],
    .empty⟩

theorem checked645 : row645.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row646 : ProjectionRecord :=
  ⟨.defect,
    [⟨(384303/1250000), (807769/625000), (5968683/5000000)⟩],
    .empty⟩

theorem checked646 : row646.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row647 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3041469/10000000), (797403/625000), (11980977/10000000)⟩],
    .empty⟩

theorem checked647 : row647.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row648 : ProjectionRecord :=
  ⟨.defect,
    [⟨(752123/2500000), (2518427/2000000), (1502511/1250000)⟩],
    .empty⟩

theorem checked648 : row648.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row649 : ProjectionRecord :=
  ⟨.defect,
    [⟨(595103/2000000), (12425401/10000000), (3013677/2500000)⟩],
    .empty⟩

theorem checked649 : row649.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row650 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1471281/5000000), (12258283/10000000), (241697/200000)⟩],
    .empty⟩

theorem checked650 : row650.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row651 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1461023/5000000), (12090817/10000000), (12110533/10000000)⟩],
    .empty⟩

theorem checked651 : row651.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row652 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2926299/10000000), (11923041/10000000), (485271/400000)⟩,
     ⟨(363139/2000000), (6114763/10000000), (3499269/5000000)⟩],
    .empty⟩

theorem checked652 : row652.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row653 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2929759/10000000), (734687/625000), (60743/50000)⟩,
     ⟨(452237/2500000), (3008557/5000000), (6992303/10000000)⟩],
    .empty⟩

theorem checked653 : row653.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row654 : ProjectionRecord :=
  ⟨.defect,
    [⟨(366931/1250000), (11594219/10000000), (3041419/2500000)⟩,
     ⟨(360989/2000000), (5925757/10000000), (174727/250000)⟩],
    .empty⟩

theorem checked654 : row654.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row655 : ProjectionRecord :=
  ⟨.defect,
    [⟨(296011/1000000), (2298173/2000000), (12239679/10000000)⟩,
     ⟨(1818581/10000000), (1172973/2000000), (7016173/10000000)⟩],
    .empty⟩

theorem checked655 : row655.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row656 : ProjectionRecord :=
  ⟨.defect,
    [⟨(149269/500000), (11401799/10000000), (616421/500000)⟩,
     ⟨(14313/78125), (5804121/10000000), (7042649/10000000)⟩],
    .empty⟩

theorem checked656 : row656.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row657 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2992951/10000000), (1413871/1250000), (12332517/10000000)⟩,
     ⟨(1837613/10000000), (2870563/5000000), (28067/40000)⟩],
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

end Sharp.Step16.Projection
