module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3710 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1362113/1000000), (2528957/1250000), (28487113/10000000)⟩],
    .empty⟩

theorem checked3710 : row3710.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row3711 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1714117/1250000), (19732893/10000000), (28375163/10000000)⟩],
    .empty⟩

theorem checked3711 : row3711.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row3712 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3435577/2500000), (9598313/5000000), (563937/200000)⟩],
    .empty⟩

theorem checked3712 : row3712.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row3713 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2757467/2000000), (18689347/10000000), (28007199/10000000)⟩],
    .empty⟩

theorem checked3713 : row3713.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row3714 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6882929/5000000), (9073473/5000000), (1110127/400000)⟩],
    .empty⟩

theorem checked3714 : row3714.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row3715 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13725351/10000000), (2200941/1250000), (27468331/10000000)⟩],
    .empty⟩

theorem checked3715 : row3715.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row3716 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6830997/5000000), (2133569/1250000), (27151653/10000000)⟩],
    .empty⟩

theorem checked3716 : row3716.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row3717 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1696557/1250000), (516493/312500), (13401181/5000000)⟩],
    .empty⟩

theorem checked3717 : row3717.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row3718 : ProjectionRecord :=
  ⟨.defect,
    [⟨(335603/250000), (7981017/5000000), (26400699/10000000)⟩],
    .empty⟩

theorem checked3718 : row3718.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row3719 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2659117/2000000), (15446971/10000000), (25998463/10000000)⟩,
     ⟨(8551913/10000000), (4998031/5000000), (3160803/2000000)⟩],
    .empty⟩

theorem checked3719 : row3719.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row3720 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13107201/10000000), (7452327/5000000), (6386323/2500000)⟩,
     ⟨(8447721/10000000), (9655107/10000000), (3870509/2500000)⟩],
    .empty⟩

theorem checked3720 : row3720.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row3721 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12939077/10000000), (899717/625000), (6273363/2500000)⟩,
     ⟨(260529/312500), (1164853/1250000), (1893621/1250000)⟩],
    .empty⟩

theorem checked3721 : row3721.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row3722 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12714187/10000000), (13861353/10000000), (983769/400000)⟩,
     ⟨(8209337/10000000), (1795889/2000000), (369659/250000)⟩],
    .empty⟩

theorem checked3722 : row3722.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row3723 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(12190257/10000000), (6663407/5000000), (2357303/1000000)⟩],
    .empty⟩

theorem checked3723 : row3723.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed265 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[9]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3710, checked3710⟩
  | ⟨1, _⟩ => ⟨row3711, checked3711⟩
  | ⟨2, _⟩ => ⟨row3712, checked3712⟩
  | ⟨3, _⟩ => ⟨row3713, checked3713⟩
  | ⟨4, _⟩ => ⟨row3714, checked3714⟩
  | ⟨5, _⟩ => ⟨row3715, checked3715⟩
  | ⟨6, _⟩ => ⟨row3716, checked3716⟩
  | ⟨7, _⟩ => ⟨row3717, checked3717⟩
  | ⟨8, _⟩ => ⟨row3718, checked3718⟩
  | ⟨9, _⟩ => ⟨row3719, checked3719⟩
  | ⟨10, _⟩ => ⟨row3720, checked3720⟩
  | ⟨11, _⟩ => ⟨row3721, checked3721⟩
  | ⟨12, _⟩ => ⟨row3722, checked3722⟩
  | ⟨13, _⟩ => ⟨row3723, checked3723⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
