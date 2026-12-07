module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3710 : ProjectionRecord :=
  ⟨.defect,
    [⟨(783587/625000), (2504753/1250000), (14158853/5000000)⟩],
    .empty⟩

theorem checked3710 : row3710.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row3711 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3155729/2500000), (9770223/5000000), (28207981/10000000)⟩],
    .empty⟩

theorem checked3711 : row3711.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row3712 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2530527/2000000), (9503627/5000000), (3504181/1250000)⟩],
    .empty⟩

theorem checked3712 : row3712.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row3713 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6347181/5000000), (1850109/1000000), (348071/125000)⟩],
    .empty⟩

theorem checked3713 : row3713.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row3714 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12677239/10000000), (3592461/2000000), (27595593/10000000)⟩],
    .empty⟩

theorem checked3714 : row3714.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row3715 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6320763/5000000), (3485169/2000000), (13656987/5000000)⟩],
    .empty⟩

theorem checked3715 : row3715.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row3716 : ProjectionRecord :=
  ⟨.defect,
    [⟨(503377/400000), (16889803/10000000), (843761/312500)⟩],
    .empty⟩

theorem checked3716 : row3716.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row3717 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12503553/10000000), (16352527/10000000), (533089/200000)⟩],
    .empty⟩

theorem checked3717 : row3717.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row3718 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1237011/1000000), (3159599/2000000), (26257563/10000000)⟩],
    .empty⟩

theorem checked3718 : row3718.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row3719 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12252017/10000000), (15285739/10000000), (40403/15625)⟩],
    .empty⟩

theorem checked3719 : row3719.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row3720 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12080993/10000000), (7374219/5000000), (25409161/10000000)⟩],
    .empty⟩

theorem checked3720 : row3720.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row3721 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1192587/1000000), (7121037/5000000), (499193/200000)⟩],
    .empty⟩

theorem checked3721 : row3721.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row3722 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5860299/5000000), (3428229/2500000), (12232259/5000000)⟩],
    .empty⟩

theorem checked3722 : row3722.check Seed.band08.val.rho (Seed.band08.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row3723 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11241863/10000000), (6594199/5000000), (2931291/1250000)⟩],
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

end Sharp.Step16.Projection
