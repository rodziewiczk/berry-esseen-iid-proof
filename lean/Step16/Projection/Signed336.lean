module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4704 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1097191/1250000), (4037473/2000000), (4815879/2500000)⟩],
    .empty⟩

theorem checked4704 : row4704.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row4705 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4390111/5000000), (9955737/5000000), (19717693/10000000)⟩],
    .empty⟩

theorem checked4705 : row4705.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row4706 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2228973/2500000), (19426767/10000000), (5031757/2500000)⟩],
    .empty⟩

theorem checked4706 : row4706.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row4707 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1144727/1250000), (9451757/5000000), (20441991/10000000)⟩],
    .empty⟩

theorem checked4707 : row4707.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row4708 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4688237/5000000), (18365249/10000000), (10343353/5000000)⟩],
    .empty⟩

theorem checked4708 : row4708.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row4709 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9577917/10000000), (356419/200000), (20870447/10000000)⟩],
    .empty⟩

theorem checked4709 : row4709.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row4710 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1218763/1250000), (17272849/10000000), (20988937/10000000)⟩],
    .empty⟩

theorem checked4710 : row4710.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row4711 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15584/15625), (3377017/2000000), (4252807/2000000)⟩],
    .empty⟩

theorem checked4711 : row4711.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row4712 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2041651/2000000), (3320177/2000000), (21674107/10000000)⟩],
    .empty⟩

theorem checked4712 : row4712.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row4713 : ProjectionRecord :=
  ⟨.defect,
    [⟨(520867/500000), (16287283/10000000), (22028901/10000000)⟩],
    .empty⟩

theorem checked4713 : row4713.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row4714 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10598839/10000000), (3986437/2500000), (11163781/5000000)⟩,
     ⟨(1156527/2000000), (853301/1000000), (12379807/10000000)⟩],
    .empty⟩

theorem checked4714 : row4714.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row4715 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5356751/5000000), (15547737/10000000), (2817997/1250000)⟩,
     ⟨(1446649/2500000), (2060619/2500000), (1225683/1000000)⟩],
    .empty⟩

theorem checked4715 : row4715.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row4716 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2166981/2000000), (3791373/2500000), (22728801/10000000)⟩,
     ⟨(1442953/2500000), (3973219/5000000), (6047047/5000000)⟩],
    .empty⟩

theorem checked4716 : row4716.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row4717 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(10798897/10000000), (3682663/2500000), (22675787/10000000)⟩],
    .empty⟩

theorem checked4717 : row4717.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed336 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4704, checked4704⟩
  | ⟨1, _⟩ => ⟨row4705, checked4705⟩
  | ⟨2, _⟩ => ⟨row4706, checked4706⟩
  | ⟨3, _⟩ => ⟨row4707, checked4707⟩
  | ⟨4, _⟩ => ⟨row4708, checked4708⟩
  | ⟨5, _⟩ => ⟨row4709, checked4709⟩
  | ⟨6, _⟩ => ⟨row4710, checked4710⟩
  | ⟨7, _⟩ => ⟨row4711, checked4711⟩
  | ⟨8, _⟩ => ⟨row4712, checked4712⟩
  | ⟨9, _⟩ => ⟨row4713, checked4713⟩
  | ⟨10, _⟩ => ⟨row4714, checked4714⟩
  | ⟨11, _⟩ => ⟨row4715, checked4715⟩
  | ⟨12, _⟩ => ⟨row4716, checked4716⟩
  | ⟨13, _⟩ => ⟨row4717, checked4717⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
