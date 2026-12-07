module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4032 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22946571/10000000), (17324587/10000000), (43894227/10000000)⟩],
    .empty⟩

theorem checked4032 : row4032.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row4033 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2289007/1000000), (8646537/5000000), (2730019/625000)⟩],
    .empty⟩

theorem checked4033 : row4033.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row4034 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22800009/10000000), (2150083/1250000), (868931/200000)⟩],
    .empty⟩

theorem checked4034 : row4034.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row4035 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11354387/5000000), (853703/500000), (10803039/2500000)⟩],
    .empty⟩

theorem checked4035 : row4035.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row4036 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2830993/1250000), (16970809/10000000), (2687237/625000)⟩],
    .empty⟩

theorem checked4036 : row4036.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row4037 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11275927/5000000), (8421471/5000000), (21379319/5000000)⟩],
    .empty⟩

theorem checked4037 : row4037.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row4038 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2811031/1250000), (16739827/10000000), (42540729/10000000)⟩],
    .empty⟩

theorem checked4038 : row4038.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row4039 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4478399/2000000), (8307043/5000000), (42303599/10000000)⟩],
    .empty⟩

theorem checked4039 : row4039.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row4040 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1114629/500000), (8243591/5000000), (42064669/10000000)⟩],
    .empty⟩

theorem checked4040 : row4040.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row4041 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1111249/500000), (1024023/625000), (41844573/10000000)⟩],
    .empty⟩

theorem checked4041 : row4041.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row4042 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1382833/625000), (406487/250000), (20802817/5000000)⟩],
    .empty⟩

theorem checked4042 : row4042.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row4043 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2738467/1250000), (8067483/5000000), (823633/200000)⟩],
    .empty⟩

theorem checked4043 : row4043.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row4044 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4341421/2000000), (1603253/1000000), (40754253/10000000)⟩],
    .empty⟩

theorem checked4044 : row4044.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row4045 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21470981/10000000), (15906523/10000000), (503789/125000)⟩],
    .empty⟩

theorem checked4045 : row4045.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed288 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4032, checked4032⟩
  | ⟨1, _⟩ => ⟨row4033, checked4033⟩
  | ⟨2, _⟩ => ⟨row4034, checked4034⟩
  | ⟨3, _⟩ => ⟨row4035, checked4035⟩
  | ⟨4, _⟩ => ⟨row4036, checked4036⟩
  | ⟨5, _⟩ => ⟨row4037, checked4037⟩
  | ⟨6, _⟩ => ⟨row4038, checked4038⟩
  | ⟨7, _⟩ => ⟨row4039, checked4039⟩
  | ⟨8, _⟩ => ⟨row4040, checked4040⟩
  | ⟨9, _⟩ => ⟨row4041, checked4041⟩
  | ⟨10, _⟩ => ⟨row4042, checked4042⟩
  | ⟨11, _⟩ => ⟨row4043, checked4043⟩
  | ⟨12, _⟩ => ⟨row4044, checked4044⟩
  | ⟨13, _⟩ => ⟨row4045, checked4045⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
