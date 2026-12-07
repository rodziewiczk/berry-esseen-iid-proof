module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2464 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1159489/2000000), (16797379/10000000), (14850029/10000000)⟩],
    .empty⟩

theorem checked2464 : row2464.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row2465 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5791137/10000000), (16632633/10000000), (15088537/10000000)⟩],
    .empty⟩

theorem checked2465 : row2465.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row2466 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2863167/5000000), (3258351/2000000), (15299851/10000000)⟩],
    .empty⟩

theorem checked2466 : row2466.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row2467 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5629101/10000000), (15916253/10000000), (15453221/10000000)⟩],
    .empty⟩

theorem checked2467 : row2467.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row2468 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5529843/10000000), (3107347/2000000), (7790207/5000000)⟩],
    .empty⟩

theorem checked2468 : row2468.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row2469 : ProjectionRecord :=
  ⟨.defect,
    [⟨(280977/500000), (7602119/5000000), (15731543/10000000)⟩],
    .empty⟩

theorem checked2469 : row2469.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row2470 : ProjectionRecord :=
  ⟨.defect,
    [⟨(177267/312500), (1483519/1000000), (7908243/5000000)⟩],
    .empty⟩

theorem checked2470 : row2470.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row2471 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5779307/10000000), (730529/500000), (3208043/2000000)⟩],
    .empty⟩

theorem checked2471 : row2471.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row2472 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5886553/10000000), (3605667/2500000), (651967/400000)⟩],
    .empty⟩

theorem checked2472 : row2472.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row2473 : ProjectionRecord :=
  ⟨.defect,
    [⟨(119743/200000), (14222657/10000000), (4133739/2500000)⟩,
     ⟨(3359031/10000000), (7322739/10000000), (4568697/5000000)⟩],
    .empty⟩

theorem checked2473 : row2473.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row2474 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3040249/5000000), (7005503/5000000), (16747193/10000000)⟩,
     ⟨(1696873/5000000), (3581211/5000000), (4578619/5000000)⟩],
    .empty⟩

theorem checked2474 : row2474.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row2475 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3083033/5000000), (1378821/1000000), (4233897/2500000)⟩,
     ⟨(856039/2500000), (3499523/5000000), (1832393/2000000)⟩],
    .empty⟩

theorem checked2475 : row2475.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row2476 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6193279/10000000), (13503011/10000000), (17053213/10000000)⟩,
     ⟨(1723251/5000000), (6827273/10000000), (9139453/10000000)⟩],
    .empty⟩

theorem checked2476 : row2476.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row2477 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3104779/5000000), (6629667/5000000), (17052489/10000000)⟩],
    .empty⟩

theorem checked2477 : row2477.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed176 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2464, checked2464⟩
  | ⟨1, _⟩ => ⟨row2465, checked2465⟩
  | ⟨2, _⟩ => ⟨row2466, checked2466⟩
  | ⟨3, _⟩ => ⟨row2467, checked2467⟩
  | ⟨4, _⟩ => ⟨row2468, checked2468⟩
  | ⟨5, _⟩ => ⟨row2469, checked2469⟩
  | ⟨6, _⟩ => ⟨row2470, checked2470⟩
  | ⟨7, _⟩ => ⟨row2471, checked2471⟩
  | ⟨8, _⟩ => ⟨row2472, checked2472⟩
  | ⟨9, _⟩ => ⟨row2473, checked2473⟩
  | ⟨10, _⟩ => ⟨row2474, checked2474⟩
  | ⟨11, _⟩ => ⟨row2475, checked2475⟩
  | ⟨12, _⟩ => ⟨row2476, checked2476⟩
  | ⟨13, _⟩ => ⟨row2477, checked2477⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
