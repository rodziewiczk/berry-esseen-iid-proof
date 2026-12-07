module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row70 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3924777/10000000), (12494801/10000000), (93143/62500)⟩],
    .empty⟩

theorem checked70 : row70.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row71 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3927171/10000000), (499419/400000), (7454081/5000000)⟩],
    .empty⟩

theorem checked71 : row71.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row72 : ProjectionRecord :=
  ⟨.defect,
    [⟨(785887/2000000), (6229491/5000000), (1864097/1250000)⟩,
     ⟨(2853019/10000000), (7336877/10000000), (1127699/1250000)⟩],
    .empty⟩

theorem checked72 : row72.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row73 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3931569/10000000), (12395453/10000000), (3729181/2500000)⟩,
     ⟨(1428589/5000000), (7308009/10000000), (566197/625000)⟩],
    .empty⟩

theorem checked73 : row73.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row74 : ProjectionRecord :=
  ⟨.defect,
    [⟨(393357/1000000), (12331949/10000000), (1865001/1250000)⟩,
     ⟨(178623/625000), (1819763/2500000), (4537247/5000000)⟩],
    .empty⟩

theorem checked74 : row74.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row75 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3935437/10000000), (1533559/1250000), (1492263/1000000)⟩,
     ⟨(22334/78125), (1450001/2000000), (1136199/1250000)⟩],
    .empty⟩

theorem checked75 : row75.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row76 : ProjectionRecord :=
  ⟨.defect,
    [⟨(393717/1000000), (488201/400000), (14924593/10000000)⟩,
     ⟨(2859529/10000000), (7220871/10000000), (4552223/5000000)⟩],
    .empty⟩

theorem checked76 : row76.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row77 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1969383/5000000), (1214161/1000000), (14925899/10000000)⟩,
     ⟨(357537/1250000), (1797913/2500000), (569941/625000)⟩],
    .empty⟩

theorem checked77 : row77.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row78 : ProjectionRecord :=
  ⟨.defect,
    [⟨(30783/78125), (3019557/2500000), (298531/200000)⟩,
     ⟨(572201/2000000), (7160631/10000000), (4566561/5000000)⟩],
    .empty⟩

theorem checked78 : row78.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row79 : ProjectionRecord :=
  ⟨.defect,
    [⟨(492693/1250000), (12014881/10000000), (14926549/10000000)⟩,
     ⟨(1429453/5000000), (7124407/10000000), (4564947/5000000)⟩],
    .empty⟩

theorem checked79 : row79.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row80 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3942723/10000000), (2987893/2500000), (7462949/5000000)⟩,
     ⟨(571349/2000000), (7088159/10000000), (4563169/5000000)⟩],
    .empty⟩

theorem checked80 : row80.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row81 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3943761/10000000), (5944151/5000000), (14924599/10000000)⟩,
     ⟨(2854521/10000000), (7051887/10000000), (9122451/10000000)⟩],
    .empty⟩

theorem checked81 : row81.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row82 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3934789/10000000), (5912537/5000000), (116233/78125)⟩,
     ⟨(22246/78125), (7014281/10000000), (9090007/10000000)⟩],
    .empty⟩

theorem checked82 : row82.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row83 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3921959/10000000), (11761889/10000000), (592541/400000)⟩,
     ⟨(2835547/10000000), (697387/1000000), (1807191/2000000)⟩],
    .empty⟩

theorem checked83 : row83.check Seed.band00.val.rho (Seed.band00.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed005 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row70, checked70⟩
  | ⟨1, _⟩ => ⟨row71, checked71⟩
  | ⟨2, _⟩ => ⟨row72, checked72⟩
  | ⟨3, _⟩ => ⟨row73, checked73⟩
  | ⟨4, _⟩ => ⟨row74, checked74⟩
  | ⟨5, _⟩ => ⟨row75, checked75⟩
  | ⟨6, _⟩ => ⟨row76, checked76⟩
  | ⟨7, _⟩ => ⟨row77, checked77⟩
  | ⟨8, _⟩ => ⟨row78, checked78⟩
  | ⟨9, _⟩ => ⟨row79, checked79⟩
  | ⟨10, _⟩ => ⟨row80, checked80⟩
  | ⟨11, _⟩ => ⟨row81, checked81⟩
  | ⟨12, _⟩ => ⟨row82, checked82⟩
  | ⟨13, _⟩ => ⟨row83, checked83⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
