module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3136 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20178573/10000000), (16642879/10000000), (39546121/10000000)⟩],
    .empty⟩

theorem checked3136 : row3136.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row3137 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5027389/2500000), (4147903/2500000), (3937077/1000000)⟩],
    .empty⟩

theorem checked3137 : row3137.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row3138 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10035433/5000000), (1035143/625000), (39213881/10000000)⟩],
    .empty⟩

theorem checked3138 : row3138.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row3139 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19999811/10000000), (16451649/10000000), (7807339/2000000)⟩],
    .empty⟩

theorem checked3139 : row3139.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row3140 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19958813/10000000), (1636241/1000000), (7775559/2000000)⟩],
    .empty⟩

theorem checked3140 : row3140.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row3141 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19864643/10000000), (4058583/2500000), (7737157/2000000)⟩],
    .empty⟩

theorem checked3141 : row3141.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row3142 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9910697/5000000), (8072663/5000000), (38524949/10000000)⟩],
    .empty⟩

theorem checked3142 : row3142.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row3143 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9873213/5000000), (2004197/1250000), (3834427/1000000)⟩],
    .empty⟩

theorem checked3143 : row3143.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row3144 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3940197/2000000), (7972393/5000000), (9545387/2500000)⟩],
    .empty⟩

theorem checked3144 : row3144.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row3145 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19604351/10000000), (395471/250000), (37987001/10000000)⟩],
    .empty⟩

theorem checked3145 : row3145.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row3146 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19546723/10000000), (15730319/10000000), (18902827/5000000)⟩],
    .empty⟩

theorem checked3146 : row3146.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row3147 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9686689/5000000), (3123929/2000000), (37462877/10000000)⟩],
    .empty⟩

theorem checked3147 : row3147.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row3148 : ProjectionRecord :=
  ⟨.defect,
    [⟨(961439/500000), (15531381/10000000), (7427281/2000000)⟩],
    .empty⟩

theorem checked3148 : row3148.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row3149 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4763257/2500000), (15421263/10000000), (9197237/2500000)⟩],
    .empty⟩

theorem checked3149 : row3149.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed224 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3136, checked3136⟩
  | ⟨1, _⟩ => ⟨row3137, checked3137⟩
  | ⟨2, _⟩ => ⟨row3138, checked3138⟩
  | ⟨3, _⟩ => ⟨row3139, checked3139⟩
  | ⟨4, _⟩ => ⟨row3140, checked3140⟩
  | ⟨5, _⟩ => ⟨row3141, checked3141⟩
  | ⟨6, _⟩ => ⟨row3142, checked3142⟩
  | ⟨7, _⟩ => ⟨row3143, checked3143⟩
  | ⟨8, _⟩ => ⟨row3144, checked3144⟩
  | ⟨9, _⟩ => ⟨row3145, checked3145⟩
  | ⟨10, _⟩ => ⟨row3146, checked3146⟩
  | ⟨11, _⟩ => ⟨row3147, checked3147⟩
  | ⟨12, _⟩ => ⟨row3148, checked3148⟩
  | ⟨13, _⟩ => ⟨row3149, checked3149⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
