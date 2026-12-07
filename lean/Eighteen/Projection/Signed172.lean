module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2408 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1445319/2500000), (16908347/10000000), (19117659/10000000)⟩],
    .empty⟩

theorem checked2408 : row2408.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row2409 : ProjectionRecord :=
  ⟨.defect,
    [⟨(45612/78125), (16618483/10000000), (19208003/10000000)⟩],
    .empty⟩

theorem checked2409 : row2409.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row2410 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1472159/2500000), (16235263/10000000), (19270443/10000000)⟩],
    .empty⟩

theorem checked2410 : row2410.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row2411 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5931713/10000000), (4953/3125), (19305689/10000000)⟩],
    .empty⟩

theorem checked2411 : row2411.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row2412 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2983593/5000000), (3092381/2000000), (9657237/5000000)⟩],
    .empty⟩

theorem checked2412 : row2412.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row2413 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1498687/2500000), (3014519/2000000), (4824389/2500000)⟩],
    .empty⟩

theorem checked2413 : row2413.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row2414 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1202833/2000000), (14682081/10000000), (2406963/1250000)⟩],
    .empty⟩

theorem checked2414 : row2414.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row2415 : ProjectionRecord :=
  ⟨.defect,
    [⟨(599023/1000000), (14247997/10000000), (19152069/10000000)⟩],
    .empty⟩

theorem checked2415 : row2415.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row2416 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5992919/10000000), (6928137/5000000), (19062943/10000000)⟩],
    .empty⟩

theorem checked2416 : row2416.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row2417 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2983439/5000000), (672617/500000), (9464827/5000000)⟩],
    .empty⟩

theorem checked2417 : row2417.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row2418 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5952649/10000000), (2615167/2000000), (9398073/5000000)⟩],
    .empty⟩

theorem checked2418 : row2418.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row2419 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1477487/2500000), (3169301/2500000), (2327547/1250000)⟩],
    .empty⟩

theorem checked2419 : row2419.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row2420 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1469557/2500000), (3079769/2500000), (9234791/5000000)⟩],
    .empty⟩

theorem checked2420 : row2420.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row2421 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5813531/10000000), (6038101/5000000), (9138167/5000000)⟩],
    .empty⟩

theorem checked2421 : row2421.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed172 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2408, checked2408⟩
  | ⟨1, _⟩ => ⟨row2409, checked2409⟩
  | ⟨2, _⟩ => ⟨row2410, checked2410⟩
  | ⟨3, _⟩ => ⟨row2411, checked2411⟩
  | ⟨4, _⟩ => ⟨row2412, checked2412⟩
  | ⟨5, _⟩ => ⟨row2413, checked2413⟩
  | ⟨6, _⟩ => ⟨row2414, checked2414⟩
  | ⟨7, _⟩ => ⟨row2415, checked2415⟩
  | ⟨8, _⟩ => ⟨row2416, checked2416⟩
  | ⟨9, _⟩ => ⟨row2417, checked2417⟩
  | ⟨10, _⟩ => ⟨row2418, checked2418⟩
  | ⟨11, _⟩ => ⟨row2419, checked2419⟩
  | ⟨12, _⟩ => ⟨row2420, checked2420⟩
  | ⟨13, _⟩ => ⟨row2421, checked2421⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
