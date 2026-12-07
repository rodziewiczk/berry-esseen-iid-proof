module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3304 : ProjectionRecord :=
  ⟨.defect,
    [⟨(501381/625000), (4681493/2500000), (2743637/1250000)⟩],
    .empty⟩

theorem checked3304 : row3304.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row3305 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4064153/5000000), (9161169/5000000), (1102919/500000)⟩],
    .empty⟩

theorem checked3305 : row3305.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row3306 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8221249/10000000), (8922367/5000000), (1106249/500000)⟩],
    .empty⟩

theorem checked3306 : row3306.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row3307 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1037497/1250000), (17363029/10000000), (22150427/10000000)⟩],
    .empty⟩

theorem checked3307 : row3307.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row3308 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4181869/5000000), (16877981/10000000), (11068137/5000000)⟩],
    .empty⟩

theorem checked3308 : row3308.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row3309 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8411977/10000000), (16390337/10000000), (22084081/10000000)⟩],
    .empty⟩

theorem checked3309 : row3309.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row3310 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2104089/2500000), (15872989/10000000), (21971273/10000000)⟩],
    .empty⟩

theorem checked3310 : row3310.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row3311 : ProjectionRecord :=
  ⟨.defect,
    [⟨(263517/312500), (15382403/10000000), (21847873/10000000)⟩],
    .empty⟩

theorem checked3311 : row3311.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row3312 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4201551/5000000), (14862089/10000000), (866641/400000)⟩],
    .empty⟩

theorem checked3312 : row3312.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row3313 : ProjectionRecord :=
  ⟨.defect,
    [⟨(522463/625000), (574409/400000), (10727063/5000000)⟩],
    .empty⟩

theorem checked3313 : row3313.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row3314 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8298423/10000000), (554397/400000), (2121081/1000000)⟩],
    .empty⟩

theorem checked3314 : row3314.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row3315 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4120779/5000000), (13388661/10000000), (2095589/1000000)⟩],
    .empty⟩

theorem checked3315 : row3315.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row3316 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1031161/1250000), (13060929/10000000), (20935701/10000000)⟩],
    .empty⟩

theorem checked3316 : row3316.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row3317 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8124229/10000000), (2549531/2000000), (20648451/10000000)⟩],
    .empty⟩

theorem checked3317 : row3317.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed236 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3304, checked3304⟩
  | ⟨1, _⟩ => ⟨row3305, checked3305⟩
  | ⟨2, _⟩ => ⟨row3306, checked3306⟩
  | ⟨3, _⟩ => ⟨row3307, checked3307⟩
  | ⟨4, _⟩ => ⟨row3308, checked3308⟩
  | ⟨5, _⟩ => ⟨row3309, checked3309⟩
  | ⟨6, _⟩ => ⟨row3310, checked3310⟩
  | ⟨7, _⟩ => ⟨row3311, checked3311⟩
  | ⟨8, _⟩ => ⟨row3312, checked3312⟩
  | ⟨9, _⟩ => ⟨row3313, checked3313⟩
  | ⟨10, _⟩ => ⟨row3314, checked3314⟩
  | ⟨11, _⟩ => ⟨row3315, checked3315⟩
  | ⟨12, _⟩ => ⟨row3316, checked3316⟩
  | ⟨13, _⟩ => ⟨row3317, checked3317⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
