module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2478 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5632479/10000000), (8492473/5000000), (2834889/2000000)⟩],
    .empty⟩

theorem checked2478 : row2478.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row2479 : ProjectionRecord :=
  ⟨.defect,
    [⟨(353097/625000), (8432593/5000000), (7222057/5000000)⟩],
    .empty⟩

theorem checked2479 : row2479.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row2480 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1396877/2500000), (3306877/2000000), (14669809/10000000)⟩],
    .empty⟩

theorem checked2480 : row2480.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row2481 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5497169/10000000), (16171891/10000000), (14841969/10000000)⟩],
    .empty⟩

theorem checked2481 : row2481.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row2482 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1357693/2500000), (15832337/10000000), (7508641/5000000)⟩],
    .empty⟩

theorem checked2482 : row2482.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row2483 : ProjectionRecord :=
  ⟨.defect,
    [⟨(134173/250000), (775163/500000), (7585563/5000000)⟩],
    .empty⟩

theorem checked2483 : row2483.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row2484 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5404277/10000000), (3848083/2500000), (7767283/5000000)⟩],
    .empty⟩

theorem checked2484 : row2484.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row2485 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1377893/2500000), (3044493/2000000), (15830653/10000000)⟩],
    .empty⟩

theorem checked2485 : row2485.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row2486 : ProjectionRecord :=
  ⟨.defect,
    [⟨(140353/250000), (15039861/10000000), (161051/100000)⟩],
    .empty⟩

theorem checked2486 : row2486.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row2487 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2855623/5000000), (14844907/10000000), (8178703/5000000)⟩,
     ⟨(4313/12500), (7763889/10000000), (1864943/2000000)⟩],
    .empty⟩

theorem checked2487 : row2487.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row2488 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2901169/5000000), (1829753/1250000), (8293571/5000000)⟩,
     ⟨(3482573/10000000), (950677/1250000), (1868109/2000000)⟩],
    .empty⟩

theorem checked2488 : row2488.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row2489 : ProjectionRecord :=
  ⟨.defect,
    [⟨(117737/200000), (14419663/10000000), (8396973/5000000)⟩,
     ⟨(3510797/10000000), (7443673/10000000), (4670841/5000000)⟩],
    .empty⟩

theorem checked2489 : row2489.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row2490 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5964301/10000000), (14190313/10000000), (8488759/5000000)⟩,
     ⟨(176747/500000), (3639537/5000000), (9327789/10000000)⟩],
    .empty⟩

theorem checked2490 : row2490.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row2491 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2997009/5000000), (13950497/10000000), (17019841/10000000)⟩],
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

end Sharp.Step16.Projection
