module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3234 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6487131/5000000), (957181/500000), (29788697/10000000)⟩],
    .empty⟩

theorem checked3234 : row3234.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row3235 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2594841/2000000), (3741293/2000000), (14789591/5000000)⟩],
    .empty⟩

theorem checked3235 : row3235.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row3236 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1296147/1000000), (9129441/5000000), (14673121/5000000)⟩],
    .empty⟩

theorem checked3236 : row3236.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row3237 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12965431/10000000), (891979/500000), (29112377/10000000)⟩],
    .empty⟩

theorem checked3237 : row3237.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row3238 : ProjectionRecord :=
  ⟨.defect,
    [⟨(161529/125000), (17392237/10000000), (28831797/10000000)⟩],
    .empty⟩

theorem checked3238 : row3238.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row3239 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12862147/10000000), (16943739/10000000), (28527517/10000000)⟩],
    .empty⟩

theorem checked3239 : row3239.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row3240 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6394897/5000000), (16498537/10000000), (14101939/5000000)⟩],
    .empty⟩

theorem checked3240 : row3240.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row3241 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12670437/10000000), (2003271/1250000), (13918323/5000000)⟩],
    .empty⟩

theorem checked3241 : row3241.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row3242 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12570447/10000000), (15597981/10000000), (5494821/2000000)⟩],
    .empty⟩

theorem checked3242 : row3242.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row3243 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12454291/10000000), (1896513/1250000), (1693207/625000)⟩],
    .empty⟩

theorem checked3243 : row3243.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row3244 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12282407/10000000), (14712381/10000000), (5332127/2000000)⟩],
    .empty⟩

theorem checked3244 : row3244.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row3245 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12146397/10000000), (14295887/10000000), (5249563/2000000)⟩],
    .empty⟩

theorem checked3245 : row3245.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row3246 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11952787/10000000), (13843901/10000000), (5157329/2000000)⟩],
    .empty⟩

theorem checked3246 : row3246.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row3247 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5742123/5000000), (3349281/2500000), (2477883/1000000)⟩],
    .empty⟩

theorem checked3247 : row3247.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed231 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3234, checked3234⟩
  | ⟨1, _⟩ => ⟨row3235, checked3235⟩
  | ⟨2, _⟩ => ⟨row3236, checked3236⟩
  | ⟨3, _⟩ => ⟨row3237, checked3237⟩
  | ⟨4, _⟩ => ⟨row3238, checked3238⟩
  | ⟨5, _⟩ => ⟨row3239, checked3239⟩
  | ⟨6, _⟩ => ⟨row3240, checked3240⟩
  | ⟨7, _⟩ => ⟨row3241, checked3241⟩
  | ⟨8, _⟩ => ⟨row3242, checked3242⟩
  | ⟨9, _⟩ => ⟨row3243, checked3243⟩
  | ⟨10, _⟩ => ⟨row3244, checked3244⟩
  | ⟨11, _⟩ => ⟨row3245, checked3245⟩
  | ⟨12, _⟩ => ⟨row3246, checked3246⟩
  | ⟨13, _⟩ => ⟨row3247, checked3247⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
