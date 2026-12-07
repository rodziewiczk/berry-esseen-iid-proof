module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3164 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16058169/10000000), (17497381/10000000), (9218197/2500000)⟩],
    .empty⟩

theorem checked3164 : row3164.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row3165 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15986087/10000000), (17328183/10000000), (36579191/10000000)⟩],
    .empty⟩

theorem checked3165 : row3165.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row3166 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7968007/5000000), (534873/312500), (9074809/2500000)⟩],
    .empty⟩

theorem checked3166 : row3166.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row3167 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7927109/5000000), (2110381/1250000), (35994213/10000000)⟩],
    .empty⟩

theorem checked3167 : row3167.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row3168 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3153291/2000000), (16654893/10000000), (35682853/10000000)⟩],
    .empty⟩

theorem checked3168 : row3168.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row3169 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3918899/2500000), (16428527/10000000), (35367311/10000000)⟩],
    .empty⟩

theorem checked3169 : row3169.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row3170 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7785267/5000000), (16194223/10000000), (35039703/10000000)⟩],
    .empty⟩

theorem checked3170 : row3170.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row3171 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15473039/10000000), (15970919/10000000), (2169733/625000)⟩],
    .empty⟩

theorem checked3171 : row3171.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row3172 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7685709/5000000), (314967/200000), (4298383/1250000)⟩],
    .empty⟩

theorem checked3172 : row3172.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row3173 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15248471/10000000), (15511617/10000000), (34041467/10000000)⟩],
    .empty⟩

theorem checked3173 : row3173.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row3174 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15138973/10000000), (3058147/2000000), (33703899/10000000)⟩],
    .empty⟩

theorem checked3174 : row3174.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row3175 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15009677/10000000), (3764243/2500000), (16675307/5000000)⟩],
    .empty⟩

theorem checked3175 : row3175.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row3176 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14772897/10000000), (2967599/2000000), (32769217/10000000)⟩],
    .empty⟩

theorem checked3176 : row3176.check Seed.band07.val.rho (Seed.band07.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row3177 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7233751/5000000), (3655007/2500000), (32050233/10000000)⟩],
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

end Sharp.Seventeen.Projection
