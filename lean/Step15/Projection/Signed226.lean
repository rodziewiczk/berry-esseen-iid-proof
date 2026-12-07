module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3164 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4652133/2500000), (1112333/625000), (1484911/400000)⟩],
    .empty⟩

theorem checked3164 : row3164.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row3165 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9263571/5000000), (8810107/5000000), (3683283/1000000)⟩],
    .empty⟩

theorem checked3165 : row3165.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row3166 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18475621/10000000), (1087909/625000), (7311939/2000000)⟩],
    .empty⟩

theorem checked3166 : row3166.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row3167 : ProjectionRecord :=
  ⟨.defect,
    [⟨(919181/500000), (17165341/10000000), (9064773/2500000)⟩],
    .empty⟩

theorem checked3167 : row3167.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row3168 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18276193/10000000), (16918769/10000000), (17973487/5000000)⟩],
    .empty⟩

theorem checked3168 : row3168.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row3169 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18176689/10000000), (1043111/625000), (8909523/2500000)⟩],
    .empty⟩

theorem checked3169 : row3169.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row3170 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9024987/5000000), (513889/312500), (8827623/2500000)⟩],
    .empty⟩

theorem checked3170 : row3170.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row3171 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17941061/10000000), (2027113/1250000), (34992453/10000000)⟩],
    .empty⟩

theorem checked3171 : row3171.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row3172 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17827627/10000000), (15990143/10000000), (1083439/312500)⟩],
    .empty⟩

theorem checked3172 : row3172.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row3173 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8844333/5000000), (15748337/10000000), (17165107/5000000)⟩],
    .empty⟩

theorem checked3173 : row3173.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row3174 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4391643/2500000), (7761677/5000000), (33999511/10000000)⟩],
    .empty⟩

theorem checked3174 : row3174.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row3175 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17420553/10000000), (15284517/10000000), (33652497/10000000)⟩],
    .empty⟩

theorem checked3175 : row3175.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row3176 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17157781/10000000), (7530763/5000000), (1654337/500000)⟩],
    .empty⟩

theorem checked3176 : row3176.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row3177 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4203493/2500000), (3709897/2500000), (8094933/2500000)⟩],
    .empty⟩

theorem checked3177 : row3177.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed226 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[2]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3164, checked3164⟩
  | ⟨1, _⟩ => ⟨row3165, checked3165⟩
  | ⟨2, _⟩ => ⟨row3166, checked3166⟩
  | ⟨3, _⟩ => ⟨row3167, checked3167⟩
  | ⟨4, _⟩ => ⟨row3168, checked3168⟩
  | ⟨5, _⟩ => ⟨row3169, checked3169⟩
  | ⟨6, _⟩ => ⟨row3170, checked3170⟩
  | ⟨7, _⟩ => ⟨row3171, checked3171⟩
  | ⟨8, _⟩ => ⟨row3172, checked3172⟩
  | ⟨9, _⟩ => ⟨row3173, checked3173⟩
  | ⟨10, _⟩ => ⟨row3174, checked3174⟩
  | ⟨11, _⟩ => ⟨row3175, checked3175⟩
  | ⟨12, _⟩ => ⟨row3176, checked3176⟩
  | ⟨13, _⟩ => ⟨row3177, checked3177⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
