module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row658 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1632067/5000000), (2629947/2000000), (11248109/10000000)⟩],
    .empty⟩

theorem checked658 : row658.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row659 : ProjectionRecord :=
  ⟨.defect,
    [⟨(816369/2500000), (13144819/10000000), (5653051/5000000)⟩],
    .empty⟩

theorem checked659 : row659.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row660 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3228883/10000000), (3244337/2500000), (2271957/2000000)⟩],
    .empty⟩

theorem checked660 : row660.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row661 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1596117/5000000), (12809381/10000000), (2852287/2500000)⟩],
    .empty⟩

theorem checked661 : row661.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row662 : ProjectionRecord :=
  ⟨.defect,
    [⟨(788889/2500000), (12640953/10000000), (1145419/1000000)⟩,
     ⟨(880409/5000000), (6394261/10000000), (1302491/2000000)⟩],
    .empty⟩

theorem checked662 : row662.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row663 : ProjectionRecord :=
  ⟨.defect,
    [⟨(389859/1250000), (12472099/10000000), (1149491/1000000)⟩,
     ⟨(1762851/10000000), (3144389/5000000), (3288831/5000000)⟩],
    .empty⟩

theorem checked663 : row663.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row664 : ProjectionRecord :=
  ⟨.defect,
    [⟨(96319/312500), (12302853/10000000), (11531313/10000000)⟩,
     ⟨(352207/2000000), (3091909/5000000), (6610777/10000000)⟩],
    .empty⟩

theorem checked664 : row664.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row665 : ProjectionRecord :=
  ⟨.defect,
    [⟨(304559/1000000), (12133251/10000000), (11563407/10000000)⟩,
     ⟨(1759221/10000000), (6078961/10000000), (207579/312500)⟩],
    .empty⟩

theorem checked665 : row665.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row666 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3018489/10000000), (5989851/5000000), (11603827/10000000)⟩,
     ⟨(441543/2500000), (1497567/2500000), (1671867/2500000)⟩],
    .empty⟩

theorem checked666 : row666.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row667 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3007463/10000000), (2377739/2000000), (11705171/10000000)⟩,
     ⟨(1781817/10000000), (592481/1000000), (6720507/10000000)⟩],
    .empty⟩

theorem checked667 : row667.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row668 : ProjectionRecord :=
  ⟨.defect,
    [⟨(752013/2500000), (11801131/10000000), (5904087/5000000)⟩,
     ⟨(44919/250000), (2930087/5000000), (6749069/10000000)⟩],
    .empty⟩

theorem checked668 : row668.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row669 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3036459/10000000), (11711677/10000000), (5953601/5000000)⟩,
     ⟨(906021/5000000), (5799117/10000000), (6781827/10000000)⟩],
    .empty⟩

theorem checked669 : row669.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row670 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1532087/5000000), (1452547/1250000), (2400417/2000000)⟩,
     ⟨(913489/5000000), (5737729/10000000), (6812311/10000000)⟩],
    .empty⟩

theorem checked670 : row670.check Seed.band01.val.rho (Seed.band01.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row671 : ProjectionRecord :=
  ⟨.defect,
    [⟨(764647/2500000), (2881819/2500000), (2388359/2000000)⟩,
     ⟨(1823227/10000000), (2836093/5000000), (6722563/10000000)⟩],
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

end Sharp.Step15.Projection
