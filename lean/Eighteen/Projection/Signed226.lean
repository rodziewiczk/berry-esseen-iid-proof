module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3164 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15037417/10000000), (8691809/5000000), (36780373/10000000)⟩],
    .empty⟩

theorem checked3164 : row3164.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row3165 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7485299/5000000), (4304089/2500000), (9122047/2500000)⟩],
    .empty⟩

theorem checked3165 : row3165.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row3166 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1865377/1250000), (17004691/10000000), (18104253/5000000)⟩],
    .empty⟩

theorem checked3166 : row3166.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row3167 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14847029/10000000), (4194471/2500000), (35904849/10000000)⟩],
    .empty⟩

theorem checked3167 : row3167.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row3168 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7382853/5000000), (2068979/1250000), (7119011/2000000)⟩],
    .empty⟩

theorem checked3168 : row3168.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row3169 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7340577/5000000), (4081819/2500000), (35280827/10000000)⟩],
    .empty⟩

theorem checked3169 : row3169.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row3170 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7294267/5000000), (16099677/10000000), (34958557/10000000)⟩],
    .empty⟩

theorem checked3170 : row3170.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row3171 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7248819/5000000), (3969519/2500000), (34635791/10000000)⟩],
    .empty⟩

theorem checked3171 : row3171.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row3172 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1800289/1250000), (3131341/2000000), (8576977/2500000)⟩],
    .empty⟩

theorem checked3172 : row3172.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row3173 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14288437/10000000), (963909/625000), (33964241/10000000)⟩],
    .empty⟩

theorem checked3173 : row3173.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row3174 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7093099/5000000), (3040663/2000000), (16813907/5000000)⟩],
    .empty⟩

theorem checked3174 : row3174.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row3175 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14065833/10000000), (3742911/2500000), (16638023/5000000)⟩],
    .empty⟩

theorem checked3175 : row3175.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row3176 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6921757/5000000), (922143/625000), (16347741/5000000)⟩],
    .empty⟩

theorem checked3176 : row3176.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row3177 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3389119/2500000), (14537927/10000000), (7994291/2500000)⟩],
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

end Sharp.Eighteen.Projection
