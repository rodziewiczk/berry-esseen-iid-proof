module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row588 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4365959/10000000), (13725843/10000000), (931591/625000)⟩],
    .empty⟩

theorem checked588 : row588.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row589 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2187889/5000000), (13643631/10000000), (1493153/1000000)⟩],
    .empty⟩

theorem checked589 : row589.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row590 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1096207/2500000), (13487631/10000000), (14953733/10000000)⟩],
    .empty⟩

theorem checked590 : row590.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row591 : ProjectionRecord :=
  ⟨.defect,
    [⟨(109827/250000), (6665813/5000000), (14972091/10000000)⟩],
    .empty⟩

theorem checked591 : row591.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row592 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1100127/2500000), (6587821/5000000), (14986631/10000000)⟩],
    .empty⟩

theorem checked592 : row592.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row593 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2187231/5000000), (6488477/5000000), (93481/62500)⟩,
     ⟨(185517/625000), (924491/1250000), (8880681/10000000)⟩],
    .empty⟩

theorem checked593 : row593.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row594 : ProjectionRecord :=
  ⟨.defect,
    [⟨(438017/1000000), (3205257/2500000), (1496409/1000000)⟩,
     ⟨(2970847/10000000), (7305837/10000000), (356723/400000)⟩],
    .empty⟩

theorem checked594 : row594.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row595 : ProjectionRecord :=
  ⟨.defect,
    [⟨(876997/2000000), (3166299/2500000), (233867/156250)⟩,
     ⟨(743339/2500000), (3607759/5000000), (358161/400000)⟩],
    .empty⟩

theorem checked595 : row595.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row596 : ProjectionRecord :=
  ⟨.defect,
    [⟨(548611/1250000), (2501897/2000000), (7483593/5000000)⟩,
     ⟨(593959/2000000), (57/80), (2239229/2500000)⟩],
    .empty⟩

theorem checked596 : row596.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row597 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2195931/5000000), (19303/15625), (14963217/10000000)⟩,
     ⟨(370361/1250000), (3517157/5000000), (8942281/10000000)⟩],
    .empty⟩

theorem checked597 : row597.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row598 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4393891/10000000), (95301/78125), (14955617/10000000)⟩,
     ⟨(2955521/10000000), (6943487/10000000), (4462809/5000000)⟩],
    .empty⟩

theorem checked598 : row598.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row599 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2197481/5000000), (6021667/5000000), (14944419/10000000)⟩,
     ⟨(736921/2500000), (6852551/10000000), (2226729/2500000)⟩],
    .empty⟩

theorem checked599 : row599.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row600 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4370943/10000000), (5928161/5000000), (1862537/1250000)⟩,
     ⟨(293877/1000000), (3379643/5000000), (1776523/2000000)⟩],
    .empty⟩

theorem checked600 : row600.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row601 : ProjectionRecord :=
  ⟨.defect,
    [⟨(868909/2000000), (5853051/5000000), (14784677/10000000)⟩,
     ⟨(2915807/10000000), (6664323/10000000), (4395001/5000000)⟩],
    .empty⟩

theorem checked601 : row601.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed042 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row588, checked588⟩
  | ⟨1, _⟩ => ⟨row589, checked589⟩
  | ⟨2, _⟩ => ⟨row590, checked590⟩
  | ⟨3, _⟩ => ⟨row591, checked591⟩
  | ⟨4, _⟩ => ⟨row592, checked592⟩
  | ⟨5, _⟩ => ⟨row593, checked593⟩
  | ⟨6, _⟩ => ⟨row594, checked594⟩
  | ⟨7, _⟩ => ⟨row595, checked595⟩
  | ⟨8, _⟩ => ⟨row596, checked596⟩
  | ⟨9, _⟩ => ⟨row597, checked597⟩
  | ⟨10, _⟩ => ⟨row598, checked598⟩
  | ⟨11, _⟩ => ⟨row599, checked599⟩
  | ⟨12, _⟩ => ⟨row600, checked600⟩
  | ⟨13, _⟩ => ⟨row601, checked601⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
