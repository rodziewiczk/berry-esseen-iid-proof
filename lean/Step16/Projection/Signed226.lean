module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3164 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8619331/5000000), (8817841/5000000), (18495611/5000000)⟩],
    .empty⟩

theorem checked3164 : row3164.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row3165 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17164321/10000000), (4365293/2500000), (7340641/2000000)⟩],
    .empty⟩

theorem checked3165 : row3165.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row3166 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4278899/2500000), (2156039/1250000), (36430471/10000000)⟩],
    .empty⟩

theorem checked3166 : row3166.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row3167 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17031317/10000000), (17009711/10000000), (36131733/10000000)⟩],
    .empty⟩

theorem checked3167 : row3167.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row3168 : ProjectionRecord :=
  ⟨.defect,
    [⟨(33879/20000), (4194259/2500000), (1433043/400000)⟩],
    .empty⟩

theorem checked3168 : row3168.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row3169 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16846893/10000000), (16549431/10000000), (8879531/2500000)⟩],
    .empty⟩

theorem checked3169 : row3169.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row3170 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1673191/1000000), (163079/100000), (35193457/10000000)⟩],
    .empty⟩

theorem checked3170 : row3170.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row3171 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3326339/2000000), (8041349/5000000), (2179819/625000)⟩],
    .empty⟩

theorem checked3171 : row3171.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row3172 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8263619/5000000), (15858257/10000000), (539943/156250)⟩],
    .empty⟩

theorem checked3172 : row3172.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row3173 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16399587/10000000), (488101/312500), (8554643/2500000)⟩],
    .empty⟩

theorem checked3173 : row3173.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row3174 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16287003/10000000), (15396527/10000000), (33889461/10000000)⟩],
    .empty⟩

theorem checked3174 : row3174.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row3175 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8076389/5000000), (15160477/10000000), (209653/62500)⟩],
    .empty⟩

theorem checked3175 : row3175.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row3176 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7954247/5000000), (14939723/10000000), (824497/250000)⟩],
    .empty⟩

theorem checked3176 : row3176.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row3177 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3117673/2000000), (3680001/2500000), (4034223/1250000)⟩],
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

end Sharp.Step16.Projection
