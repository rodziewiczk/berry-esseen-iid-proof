module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row602 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3414357/10000000), (6691911/5000000), (3479963/2500000)⟩],
    .empty⟩

theorem checked602 : row602.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row603 : ProjectionRecord :=
  ⟨.defect,
    [⟨(342313/1000000), (13300273/10000000), (1395363/1000000)⟩],
    .empty⟩

theorem checked603 : row603.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row604 : ProjectionRecord :=
  ⟨.defect,
    [⟨(85781/250000), (2628187/2000000), (13983213/10000000)⟩],
    .empty⟩

theorem checked604 : row604.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row605 : ProjectionRecord :=
  ⟨.defect,
    [⟨(687731/2000000), (12981453/10000000), (14008623/10000000)⟩],
    .empty⟩

theorem checked605 : row605.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row606 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3445347/10000000), (6410929/5000000), (14029887/10000000)⟩],
    .empty⟩

theorem checked606 : row606.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row607 : ProjectionRecord :=
  ⟨.defect,
    [⟨(685377/2000000), (12624419/10000000), (7005431/5000000)⟩],
    .empty⟩

theorem checked607 : row607.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row608 : ProjectionRecord :=
  ⟨.defect,
    [⟨(686411/2000000), (12464611/10000000), (7012023/5000000)⟩],
    .empty⟩

theorem checked608 : row608.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row609 : ProjectionRecord :=
  ⟨.defect,
    [⟨(343643/1000000), (12304777/10000000), (2806633/2000000)⟩],
    .empty⟩

theorem checked609 : row609.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row610 : ProjectionRecord :=
  ⟨.defect,
    [⟨(859997/2500000), (3036237/2500000), (14038251/10000000)⟩],
    .empty⟩

theorem checked610 : row610.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row611 : ProjectionRecord :=
  ⟨.defect,
    [⟨(430339/1250000), (5992577/5000000), (14039339/10000000)⟩],
    .empty⟩

theorem checked611 : row611.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row612 : ProjectionRecord :=
  ⟨.defect,
    [⟨(430573/1250000), (5912713/5000000), (14036461/10000000)⟩],
    .empty⟩

theorem checked612 : row612.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row613 : ProjectionRecord :=
  ⟨.defect,
    [⟨(344559/1000000), (2333159/2000000), (1753707/1250000)⟩,
     ⟨(570899/2500000), (6455089/10000000), (8219691/10000000)⟩],
    .empty⟩

theorem checked613 : row613.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row614 : ProjectionRecord :=
  ⟨.defect,
    [⟨(861429/2500000), (11512461/10000000), (14018959/10000000)⟩,
     ⟨(284541/1250000), (3181293/5000000), (8202237/10000000)⟩],
    .empty⟩

theorem checked614 : row614.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row615 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(851531/2500000), (5666133/5000000), (3471319/2500000)⟩],
    .empty⟩

theorem checked615 : row615.check Seed.band01.val.rho (Seed.band01.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed043 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row602, checked602⟩
  | ⟨1, _⟩ => ⟨row603, checked603⟩
  | ⟨2, _⟩ => ⟨row604, checked604⟩
  | ⟨3, _⟩ => ⟨row605, checked605⟩
  | ⟨4, _⟩ => ⟨row606, checked606⟩
  | ⟨5, _⟩ => ⟨row607, checked607⟩
  | ⟨6, _⟩ => ⟨row608, checked608⟩
  | ⟨7, _⟩ => ⟨row609, checked609⟩
  | ⟨8, _⟩ => ⟨row610, checked610⟩
  | ⟨9, _⟩ => ⟨row611, checked611⟩
  | ⟨10, _⟩ => ⟨row612, checked612⟩
  | ⟨11, _⟩ => ⟨row613, checked613⟩
  | ⟨12, _⟩ => ⟨row614, checked614⟩
  | ⟨13, _⟩ => ⟨row615, checked615⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
