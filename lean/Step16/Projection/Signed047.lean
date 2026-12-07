module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row658 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1482979/5000000), (13001533/10000000), (11090613/10000000)⟩],
    .empty⟩

theorem checked658 : row658.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row659 : ProjectionRecord :=
  ⟨.defect,
    [⟨(741809/2500000), (6498583/5000000), (5574693/5000000)⟩],
    .empty⟩

theorem checked659 : row659.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row660 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1466513/5000000), (12829417/10000000), (11203833/10000000)⟩],
    .empty⟩

theorem checked660 : row660.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row661 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1449383/5000000), (6330581/5000000), (11253947/10000000)⟩],
    .empty⟩

theorem checked661 : row661.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row662 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2864481/10000000), (2498487/2000000), (5649861/5000000)⟩],
    .empty⟩

theorem checked662 : row662.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row663 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2830193/10000000), (12323271/10000000), (5670579/5000000)⟩],
    .empty⟩

theorem checked663 : row663.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row664 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2795927/10000000), (2430741/2000000), (5689129/5000000)⟩],
    .empty⟩

theorem checked664 : row664.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row665 : ProjectionRecord :=
  ⟨.defect,
    [⟨(552341/2000000), (5991887/5000000), (1141103/1000000)⟩,
     ⟨(1601981/10000000), (373827/625000), (3262871/5000000)⟩],
    .empty⟩

theorem checked665 : row665.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row666 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2736349/10000000), (5915019/5000000), (1431531/1250000)⟩,
     ⟨(1608289/10000000), (368321/625000), (3285471/5000000)⟩],
    .empty⟩

theorem checked666 : row666.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row667 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2725983/10000000), (2934681/2500000), (1155427/1000000)⟩,
     ⟨(1622687/10000000), (2914099/5000000), (6603837/10000000)⟩],
    .empty⟩

theorem checked667 : row667.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row668 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2725871/10000000), (2912703/2500000), (1165789/1000000)⟩,
     ⟨(409101/2500000), (5763973/10000000), (265279/400000)⟩],
    .empty⟩

theorem checked668 : row668.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row669 : ProjectionRecord :=
  ⟨.defect,
    [⟨(688097/2500000), (722563/625000), (5878757/5000000)⟩,
     ⟨(825193/5000000), (5703121/10000000), (3331929/5000000)⟩],
    .empty⟩

theorem checked669 : row669.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row670 : ProjectionRecord :=
  ⟨.defect,
    [⟨(138913/500000), (5734679/5000000), (11852971/10000000)⟩,
     ⟨(104003/625000), (1410491/2500000), (836683/1250000)⟩],
    .empty⟩

theorem checked670 : row670.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row671 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1386497/5000000), (11375907/10000000), (2948119/2500000)⟩,
     ⟨(831709/5000000), (1394239/2500000), (6623737/10000000)⟩],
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

end Sharp.Step16.Projection
