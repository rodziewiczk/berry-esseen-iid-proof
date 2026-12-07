module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row224 : ProjectionRecord :=
  ⟨.defect,
    [⟨(209581/1000000), (5925077/5000000), (4678101/5000000)⟩,
     ⟨(1132691/10000000), (5790761/10000000), (1081923/2000000)⟩],
    .empty⟩

theorem checked224 : row224.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row225 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2110733/10000000), (742163/625000), (2354191/2500000)⟩,
     ⟨(564999/5000000), (2898231/5000000), (5457099/10000000)⟩],
    .empty⟩

theorem checked225 : row225.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row226 : ProjectionRecord :=
  ⟨.defect,
    [⟨(83877/400000), (2359039/2000000), (1180501/1250000)⟩,
     ⟨(1123331/10000000), (2879951/5000000), (1099861/2000000)⟩],
    .empty⟩

theorem checked226 : row226.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row227 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1040057/5000000), (11698577/10000000), (2367513/2500000)⟩,
     ⟨(1115771/10000000), (1428429/2500000), (8657/15625)⟩],
    .empty⟩

theorem checked227 : row227.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row228 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2063317/10000000), (11601833/10000000), (2373723/2500000)⟩,
     ⟨(1108219/10000000), (5667339/10000000), (2790583/5000000)⟩],
    .empty⟩

theorem checked228 : row228.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row229 : ProjectionRecord :=
  ⟨.defect,
    [⟨(63961/312500), (11506211/10000000), (9518529/10000000)⟩,
     ⟨(1100729/10000000), (1405339/2500000), (5611377/10000000)⟩],
    .empty⟩

theorem checked229 : row229.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row230 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1020403/5000000), (11443659/10000000), (1914163/2000000)⟩,
     ⟨(1107303/10000000), (2792687/5000000), (706663/1250000)⟩],
    .empty⟩

theorem checked230 : row230.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row231 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1017887/5000000), (2278977/2000000), (4816733/5000000)⟩,
     ⟨(1115791/10000000), (5549513/10000000), (89003/156250)⟩],
    .empty⟩

theorem checked231 : row231.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row232 : ProjectionRecord :=
  ⟨.defect,
    [⟨(203069/1000000), (22691/20000), (9695041/10000000)⟩,
     ⟨(1124317/10000000), (1378397/2500000), (5738611/10000000)⟩],
    .empty⟩

theorem checked232 : row232.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row233 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1012779/5000000), (11295511/10000000), (9755527/10000000)⟩,
     ⟨(1132063/10000000), (684713/1250000), (2885977/5000000)⟩],
    .empty⟩

theorem checked233 : row233.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row234 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1010191/5000000), (11244927/10000000), (1962983/2000000)⟩,
     ⟨(569291/5000000), (544199/1000000), (5792039/10000000)⟩],
    .empty⟩

theorem checked234 : row234.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row235 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1007583/5000000), (5596877/5000000), (1974639/2000000)⟩,
     ⟨(1145039/10000000), (2703113/5000000), (1452859/2500000)⟩],
    .empty⟩

theorem checked235 : row235.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row236 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1004957/5000000), (5571001/5000000), (9915131/10000000)⟩,
     ⟨(287383/2500000), (5370419/10000000), (1452737/2500000)⟩,
     ⟨(569367/5000000), (5275429/10000000), (1132677/2000000)⟩],
    .empty⟩

theorem checked236 : row236.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row237 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2004631/10000000), (11089677/10000000), (2473579/2500000)⟩,
     ⟨(229643/2000000), (5334237/10000000), (719039/1250000)⟩],
    .empty⟩

theorem checked237 : row237.check Seed.band00.val.rho (Seed.band00.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed016 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row224, checked224⟩
  | ⟨1, _⟩ => ⟨row225, checked225⟩
  | ⟨2, _⟩ => ⟨row226, checked226⟩
  | ⟨3, _⟩ => ⟨row227, checked227⟩
  | ⟨4, _⟩ => ⟨row228, checked228⟩
  | ⟨5, _⟩ => ⟨row229, checked229⟩
  | ⟨6, _⟩ => ⟨row230, checked230⟩
  | ⟨7, _⟩ => ⟨row231, checked231⟩
  | ⟨8, _⟩ => ⟨row232, checked232⟩
  | ⟨9, _⟩ => ⟨row233, checked233⟩
  | ⟨10, _⟩ => ⟨row234, checked234⟩
  | ⟨11, _⟩ => ⟨row235, checked235⟩
  | ⟨12, _⟩ => ⟨row236, checked236⟩
  | ⟨13, _⟩ => ⟨row237, checked237⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
