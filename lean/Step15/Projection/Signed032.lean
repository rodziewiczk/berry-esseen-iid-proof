module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row448 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7538451/10000000), (13401501/10000000), (2195867/1000000)⟩],
    .empty⟩

theorem checked448 : row448.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row449 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7538293/10000000), (13393729/10000000), (2194443/1000000)⟩],
    .empty⟩

theorem checked449 : row449.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row450 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7538033/10000000), (6692841/5000000), (10964957/5000000)⟩],
    .empty⟩

theorem checked450 : row450.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row451 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7537669/10000000), (6688681/5000000), (21915123/10000000)⟩],
    .empty⟩

theorem checked451 : row451.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row452 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7537201/10000000), (534751/400000), (10950029/5000000)⟩],
    .empty⟩

theorem checked452 : row452.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row453 : ProjectionRecord :=
  ⟨.defect,
    [⟨(753663/1000000), (3339981/2500000), (21884721/10000000)⟩],
    .empty⟩

theorem checked453 : row453.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row454 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1883989/2500000), (13332273/10000000), (2733639/1250000)⟩,
     ⟨(279873/500000), (140563/156250), (1679839/1250000)⟩],
    .empty⟩

theorem checked454 : row454.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row455 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7535179/10000000), (830863/625000), (21853233/10000000)⟩,
     ⟨(1399841/2500000), (8976479/10000000), (13445073/10000000)⟩],
    .empty⟩

theorem checked455 : row455.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row456 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1880381/2500000), (6627687/5000000), (4359569/2000000)⟩,
     ⟨(1398597/2500000), (8954907/10000000), (2684507/2000000)⟩],
    .empty⟩

theorem checked456 : row456.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row457 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3741301/5000000), (13191891/10000000), (21713717/10000000)⟩,
     ⟨(2793551/5000000), (8930513/10000000), (3347461/2500000)⟩],
    .empty⟩

theorem checked457 : row457.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row458 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7467291/10000000), (328879/250000), (21653267/10000000)⟩,
     ⟨(5579457/10000000), (278397/312500), (13356133/10000000)⟩],
    .empty⟩

theorem checked458 : row458.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row459 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1862971/2500000), (13118453/10000000), (5398133/2500000)⟩,
     ⟨(278491/500000), (8886501/10000000), (53261/40000)⟩],
    .empty⟩

theorem checked459 : row459.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row460 : ProjectionRecord :=
  ⟨.defect,
    [⟨(232387/312500), (13081773/10000000), (4306303/2000000)⟩,
     ⟨(694813/1250000), (4431331/5000000), (13272567/10000000)⟩],
    .empty⟩

theorem checked460 : row460.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row461 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7420791/10000000), (13045117/10000000), (21470223/10000000)⟩,
     ⟨(5547183/10000000), (4417893/5000000), (1653717/1250000)⟩],
    .empty⟩

theorem checked461 : row461.check Seed.band01.val.rho (Seed.band01.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed032 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row448, checked448⟩
  | ⟨1, _⟩ => ⟨row449, checked449⟩
  | ⟨2, _⟩ => ⟨row450, checked450⟩
  | ⟨3, _⟩ => ⟨row451, checked451⟩
  | ⟨4, _⟩ => ⟨row452, checked452⟩
  | ⟨5, _⟩ => ⟨row453, checked453⟩
  | ⟨6, _⟩ => ⟨row454, checked454⟩
  | ⟨7, _⟩ => ⟨row455, checked455⟩
  | ⟨8, _⟩ => ⟨row456, checked456⟩
  | ⟨9, _⟩ => ⟨row457, checked457⟩
  | ⟨10, _⟩ => ⟨row458, checked458⟩
  | ⟨11, _⟩ => ⟨row459, checked459⟩
  | ⟨12, _⟩ => ⟨row460, checked460⟩
  | ⟨13, _⟩ => ⟨row461, checked461⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
