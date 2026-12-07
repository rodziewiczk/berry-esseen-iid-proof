module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4312 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4267923/5000000), (20325637/10000000), (3081029/2000000)⟩],
    .empty⟩

theorem checked4312 : row4312.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 0 := by decide +kernel

def row4313 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8673871/10000000), (10187507/5000000), (15877841/10000000)⟩],
    .empty⟩

theorem checked4313 : row4313.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 1 := by decide +kernel

def row4314 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2164643/2500000), (400627/200000), (16326039/10000000)⟩],
    .empty⟩

theorem checked4314 : row4314.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 2 := by decide +kernel

def row4315 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8702537/10000000), (1996851/1000000), (16983597/10000000)⟩],
    .empty⟩

theorem checked4315 : row4315.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 3 := by decide +kernel

def row4316 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8708879/10000000), (19867811/10000000), (4399079/2500000)⟩],
    .empty⟩

theorem checked4316 : row4316.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 4 := by decide +kernel

def row4317 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4366633/5000000), (19764349/10000000), (568803/312500)⟩],
    .empty⟩

theorem checked4317 : row4317.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 5 := by decide +kernel

def row4318 : ProjectionRecord :=
  ⟨.defect,
    [⟨(108987/125000), (19611643/10000000), (18748417/10000000)⟩],
    .empty⟩

theorem checked4318 : row4318.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 6 := by decide +kernel

def row4319 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1087177/1250000), (2429429/1250000), (3852181/2000000)⟩],
    .empty⟩

theorem checked4319 : row4319.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 7 := by decide +kernel

def row4320 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8792679/10000000), (19232797/10000000), (4933473/2500000)⟩,
     ⟨(612629/1000000), (10764447/10000000), (1544053/1250000)⟩],
    .empty⟩

theorem checked4320 : row4320.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 8 := by decide +kernel

def row4321 : ProjectionRecord :=
  ⟨.defect,
    [⟨(449887/500000), (19008191/10000000), (4033937/2000000)⟩,
     ⟨(195741/312500), (2110371/2000000), (631673/500000)⟩],
    .empty⟩

theorem checked4321 : row4321.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 9 := by decide +kernel

def row4322 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9188643/10000000), (3751683/2000000), (20563193/10000000)⟩,
     ⟨(1265743/2000000), (5164757/5000000), (6344853/5000000)⟩],
    .empty⟩

theorem checked4322 : row4322.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 10 := by decide +kernel

def row4323 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1170757/1250000), (2310787/1250000), (1045769/500000)⟩,
     ⟨(6354209/10000000), (2524729/2500000), (1578867/1250000)⟩],
    .empty⟩

theorem checked4323 : row4323.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 11 := by decide +kernel

def row4324 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9500091/10000000), (18169141/10000000), (10601661/5000000)⟩,
     ⟨(3182697/5000000), (9857731/10000000), (6265859/5000000)⟩,
     ⟨(761123/1250000), (4676753/5000000), (2294903/2000000)⟩],
    .empty⟩

theorem checked4324 : row4324.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 12 := by decide +kernel

def row4325 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(961217/1000000), (8915591/5000000), (21435741/10000000)⟩,
     ⟨(6277831/10000000), (150141/156250), (94778/78125)⟩],
    .empty⟩

theorem checked4325 : row4325.check Seed.band09.val.rho (Seed.band09.val.signs[20]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed308 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[20]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4312, checked4312⟩
  | ⟨1, _⟩ => ⟨row4313, checked4313⟩
  | ⟨2, _⟩ => ⟨row4314, checked4314⟩
  | ⟨3, _⟩ => ⟨row4315, checked4315⟩
  | ⟨4, _⟩ => ⟨row4316, checked4316⟩
  | ⟨5, _⟩ => ⟨row4317, checked4317⟩
  | ⟨6, _⟩ => ⟨row4318, checked4318⟩
  | ⟨7, _⟩ => ⟨row4319, checked4319⟩
  | ⟨8, _⟩ => ⟨row4320, checked4320⟩
  | ⟨9, _⟩ => ⟨row4321, checked4321⟩
  | ⟨10, _⟩ => ⟨row4322, checked4322⟩
  | ⟨11, _⟩ => ⟨row4323, checked4323⟩
  | ⟨12, _⟩ => ⟨row4324, checked4324⟩
  | ⟨13, _⟩ => ⟨row4325, checked4325⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
