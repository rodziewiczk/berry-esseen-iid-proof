module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4284 : ProjectionRecord :=
  ⟨.defect,
    [⟨(562469/625000), (5036277/2500000), (16895497/10000000)⟩],
    .empty⟩

theorem checked4284 : row4284.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row4285 : ProjectionRecord :=
  ⟨.defect,
    [⟨(567311/625000), (10020277/5000000), (2170109/1250000)⟩],
    .empty⟩

theorem checked4285 : row4285.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row4286 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1123523/1250000), (19591991/10000000), (8874361/5000000)⟩],
    .empty⟩

theorem checked4286 : row4286.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row4287 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2231401/2500000), (19159153/10000000), (18112041/10000000)⟩],
    .empty⟩

theorem checked4287 : row4287.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row4288 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8831441/10000000), (18704683/10000000), (18401313/10000000)⟩],
    .empty⟩

theorem checked4288 : row4288.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row4289 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4457989/5000000), (18461569/10000000), (18868909/10000000)⟩],
    .empty⟩

theorem checked4289 : row4289.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row4290 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9190837/10000000), (2286987/1250000), (19403907/10000000)⟩],
    .empty⟩

theorem checked4290 : row4290.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row4291 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9450843/10000000), (18100427/10000000), (9946747/5000000)⟩],
    .empty⟩

theorem checked4291 : row4291.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row4292 : ProjectionRecord :=
  ⟨.defect,
    [⟨(603833/625000), (17851251/10000000), (20313041/10000000)⟩,
     ⟨(6072401/10000000), (4960897/5000000), (6129431/5000000)⟩],
    .empty⟩

theorem checked4292 : row4292.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row4293 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9895147/10000000), (17607311/10000000), (64739/31250)⟩,
     ⟨(1237201/2000000), (2422671/2500000), (1242511/1000000)⟩],
    .empty⟩

theorem checked4293 : row4293.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row4294 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5035339/5000000), (135219/78125), (420903/200000)⟩,
     ⟨(6227151/10000000), (1889327/2000000), (1239433/1000000)⟩],
    .empty⟩

theorem checked4294 : row4294.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row4295 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10225937/10000000), (132697/78125), (21327201/10000000)⟩,
     ⟨(6252511/10000000), (4596373/5000000), (770481/625000)⟩],
    .empty⟩

theorem checked4295 : row4295.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row4296 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10359451/10000000), (16640069/10000000), (10780991/5000000)⟩,
     ⟨(626157/1000000), (8930133/10000000), (2444707/2000000)⟩],
    .empty⟩

theorem checked4296 : row4296.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row4297 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10435207/10000000), (16273919/10000000), (21678653/10000000)⟩,
     ⟨(3088677/5000000), (8656963/10000000), (5932833/5000000)⟩],
    .empty⟩

theorem checked4297 : row4297.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed306 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[18]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4284, checked4284⟩
  | ⟨1, _⟩ => ⟨row4285, checked4285⟩
  | ⟨2, _⟩ => ⟨row4286, checked4286⟩
  | ⟨3, _⟩ => ⟨row4287, checked4287⟩
  | ⟨4, _⟩ => ⟨row4288, checked4288⟩
  | ⟨5, _⟩ => ⟨row4289, checked4289⟩
  | ⟨6, _⟩ => ⟨row4290, checked4290⟩
  | ⟨7, _⟩ => ⟨row4291, checked4291⟩
  | ⟨8, _⟩ => ⟨row4292, checked4292⟩
  | ⟨9, _⟩ => ⟨row4293, checked4293⟩
  | ⟨10, _⟩ => ⟨row4294, checked4294⟩
  | ⟨11, _⟩ => ⟨row4295, checked4295⟩
  | ⟨12, _⟩ => ⟨row4296, checked4296⟩
  | ⟨13, _⟩ => ⟨row4297, checked4297⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
