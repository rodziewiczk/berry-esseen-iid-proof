module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2478 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1202767/2500000), (4187971/2500000), (2784867/2000000)⟩],
    .empty⟩

theorem checked2478 : row2478.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row2479 : ProjectionRecord :=
  ⟨.defect,
    [⟨(602771/1250000), (16629453/10000000), (14193309/10000000)⟩],
    .empty⟩

theorem checked2479 : row2479.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row2480 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1191107/2500000), (16295891/10000000), (360487/250000)⟩],
    .empty⟩

theorem checked2480 : row2480.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row2481 : ProjectionRecord :=
  ⟨.defect,
    [⟨(117111/250000), (3983357/2500000), (14594989/10000000)⟩],
    .empty⟩

theorem checked2481 : row2481.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row2482 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4622883/10000000), (15590967/10000000), (3692651/2500000)⟩],
    .empty⟩

theorem checked2482 : row2482.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row2483 : ProjectionRecord :=
  ⟨.defect,
    [⟨(285387/625000), (15262101/10000000), (14927801/10000000)⟩],
    .empty⟩

theorem checked2483 : row2483.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row2484 : ProjectionRecord :=
  ⟨.defect,
    [⟨(459721/1000000), (3029253/2000000), (15289433/10000000)⟩],
    .empty⟩

theorem checked2484 : row2484.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row2485 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1173019/2500000), (14975361/10000000), (48711/31250)⟩],
    .empty⟩

theorem checked2485 : row2485.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row2486 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2391371/5000000), (2958337/2000000), (99149/62500)⟩],
    .empty⟩

theorem checked2486 : row2486.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row2487 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4868611/10000000), (3648909/2500000), (1611789/1000000)⟩],
    .empty⟩

theorem checked2487 : row2487.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row2488 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4949143/10000000), (14387639/10000000), (16349241/10000000)⟩],
    .empty⟩

theorem checked2488 : row2488.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row2489 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1255963/2500000), (7084079/5000000), (16557529/10000000)⟩,
     ⟨(301351/1000000), (3636281/5000000), (9075837/10000000)⟩],
    .empty⟩

theorem checked2489 : row2489.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row2490 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2546157/5000000), (1393769/1000000), (16742453/10000000)⟩],
    .empty⟩

theorem checked2490 : row2490.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row2491 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(511849/1000000), (107006/78125), (8392619/5000000)⟩],
    .empty⟩

theorem checked2491 : row2491.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed177 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[17]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2478, checked2478⟩
  | ⟨1, _⟩ => ⟨row2479, checked2479⟩
  | ⟨2, _⟩ => ⟨row2480, checked2480⟩
  | ⟨3, _⟩ => ⟨row2481, checked2481⟩
  | ⟨4, _⟩ => ⟨row2482, checked2482⟩
  | ⟨5, _⟩ => ⟨row2483, checked2483⟩
  | ⟨6, _⟩ => ⟨row2484, checked2484⟩
  | ⟨7, _⟩ => ⟨row2485, checked2485⟩
  | ⟨8, _⟩ => ⟨row2486, checked2486⟩
  | ⟨9, _⟩ => ⟨row2487, checked2487⟩
  | ⟨10, _⟩ => ⟨row2488, checked2488⟩
  | ⟨11, _⟩ => ⟨row2489, checked2489⟩
  | ⟨12, _⟩ => ⟨row2490, checked2490⟩
  | ⟨13, _⟩ => ⟨row2491, checked2491⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
