module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row658 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2720241/10000000), (12880269/10000000), (1096157/1000000)⟩],
    .empty⟩

theorem checked658 : row658.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row659 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2721461/10000000), (321909/250000), (172203/156250)⟩],
    .empty⟩

theorem checked659 : row659.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row660 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1344671/5000000), (12708377/10000000), (5538039/5000000)⟩],
    .empty⟩

theorem checked660 : row660.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row661 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1328589/5000000), (12539879/10000000), (11126817/10000000)⟩],
    .empty⟩

theorem checked661 : row661.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row662 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2624993/10000000), (12370901/10000000), (2793301/2500000)⟩],
    .empty⟩

theorem checked662 : row662.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row663 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2592807/10000000), (3050369/2500000), (5607619/5000000)⟩],
    .empty⟩

theorem checked663 : row663.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row664 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1280321/5000000), (6015821/5000000), (11252921/10000000)⟩],
    .empty⟩

theorem checked664 : row664.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row665 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1264261/5000000), (11861433/10000000), (11286259/10000000)⟩],
    .empty⟩

theorem checked665 : row665.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row666 : ProjectionRecord :=
  ⟨.defect,
    [⟨(25047/100000), (2341507/2000000), (11328141/10000000)⟩],
    .empty⟩

theorem checked666 : row666.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row667 : ProjectionRecord :=
  ⟨.defect,
    [⟨(62373/250000), (11615959/10000000), (457229/400000)⟩],
    .empty⟩

theorem checked667 : row667.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row668 : ProjectionRecord :=
  ⟨.defect,
    [⟨(623567/2500000), (46111/40000), (5767429/5000000)⟩,
     ⟨(188093/1250000), (5687147/10000000), (261539/400000)⟩],
    .empty⟩

theorem checked668 : row668.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row669 : ProjectionRecord :=
  ⟨.defect,
    [⟨(629783/2500000), (714853/625000), (363593/312500)⟩,
     ⟨(758821/5000000), (703307/1250000), (6569633/10000000)⟩],
    .empty⟩

theorem checked669 : row669.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row670 : ProjectionRecord :=
  ⟨.defect,
    [⟨(254339/1000000), (113457/100000), (11730909/10000000)⟩,
     ⟨(765121/5000000), (139137/250000), (6598511/10000000)⟩],
    .empty⟩

theorem checked670 : row670.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row671 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2538411/10000000), (11251951/10000000), (11670237/10000000)⟩],
    .empty⟩

theorem checked671 : row671.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed047 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row658, checked658⟩
  | ⟨1, _⟩ => ⟨row659, checked659⟩
  | ⟨2, _⟩ => ⟨row660, checked660⟩
  | ⟨3, _⟩ => ⟨row661, checked661⟩
  | ⟨4, _⟩ => ⟨row662, checked662⟩
  | ⟨5, _⟩ => ⟨row663, checked663⟩
  | ⟨6, _⟩ => ⟨row664, checked664⟩
  | ⟨7, _⟩ => ⟨row665, checked665⟩
  | ⟨8, _⟩ => ⟨row666, checked666⟩
  | ⟨9, _⟩ => ⟨row667, checked667⟩
  | ⟨10, _⟩ => ⟨row668, checked668⟩
  | ⟨11, _⟩ => ⟨row669, checked669⟩
  | ⟨12, _⟩ => ⟨row670, checked670⟩
  | ⟨13, _⟩ => ⟨row671, checked671⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
