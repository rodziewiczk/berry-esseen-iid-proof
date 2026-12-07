module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row644 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3476081/10000000), (1340617/1000000), (6031477/5000000)⟩],
    .empty⟩

theorem checked644 : row644.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row645 : ProjectionRecord :=
  ⟨.defect,
    [⟨(864641/2500000), (6659519/5000000), (3028109/2500000)⟩],
    .empty⟩

theorem checked645 : row645.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row646 : ProjectionRecord :=
  ⟨.defect,
    [⟨(684481/2000000), (13150329/10000000), (6078741/5000000)⟩],
    .empty⟩

theorem checked646 : row646.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row647 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3386241/10000000), (3245323/2500000), (12198097/10000000)⟩],
    .empty⟩

theorem checked647 : row647.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row648 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1675049/5000000), (6405979/5000000), (12234289/10000000)⟩],
    .empty⟩

theorem checked648 : row648.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row649 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1656999/5000000), (6321181/5000000), (1533259/1250000)⟩,
     ⟨(1999183/10000000), (6532711/10000000), (881401/1250000)⟩],
    .empty⟩

theorem checked649 : row649.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row650 : ProjectionRecord :=
  ⟨.defect,
    [⟨(204873/625000), (1559067/1250000), (12293461/10000000)⟩,
     ⟨(15608/78125), (1606899/2500000), (7082903/10000000)⟩],
    .empty⟩

theorem checked650 : row650.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row651 : ProjectionRecord :=
  ⟨.defect,
    [⟨(813661/2500000), (6151257/5000000), (492659/400000)⟩,
     ⟨(1996707/10000000), (3161821/5000000), (7115303/10000000)⟩],
    .empty⟩

theorem checked651 : row651.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row652 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1613071/5000000), (12086473/10000000), (1536201/1250000)⟩,
     ⟨(399011/2000000), (6220483/10000000), (3572153/5000000)⟩],
    .empty⟩

theorem checked652 : row652.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row653 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3229417/10000000), (1191601/1000000), (1538011/1250000)⟩,
     ⟨(1987519/10000000), (6120941/10000000), (7135557/10000000)⟩],
    .empty⟩

theorem checked653 : row653.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row654 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1617547/5000000), (117529/100000), (1539857/1250000)⟩,
     ⟨(198291/1000000), (75347/125000), (3564891/5000000)⟩],
    .empty⟩

theorem checked654 : row654.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row655 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1630571/5000000), (11647323/10000000), (12390613/10000000)⟩,
     ⟨(1997309/10000000), (1491297/2500000), (1430931/2000000)⟩],
    .empty⟩

theorem checked655 : row655.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row656 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20549/62500), (11556291/10000000), (1247731/1000000)⟩,
     ⟨(502883/2500000), (2951431/5000000), (3589471/5000000)⟩],
    .empty⟩

theorem checked656 : row656.check Seed.band01.val.rho (Seed.band01.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row657 : ProjectionRecord :=
  ⟨.defect,
    [⟨(131843/400000), (28659/25000), (12481877/10000000)⟩,
     ⟨(2014049/10000000), (2919119/5000000), (1782957/2500000)⟩],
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

end Sharp.Step15.Projection
