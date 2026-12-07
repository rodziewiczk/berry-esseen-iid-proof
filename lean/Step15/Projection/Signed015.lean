module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row210 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2728163/10000000), (12132449/10000000), (2008203/2000000)⟩,
     ⟨(1471619/10000000), (5993641/10000000), (288923/500000)⟩],
    .empty⟩

theorem checked210 : row210.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row211 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2727019/10000000), (2425219/2000000), (1006847/1000000)⟩,
     ⟨(1468147/10000000), (1499357/2500000), (5841713/10000000)⟩],
    .empty⟩

theorem checked211 : row211.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row212 : ProjectionRecord :=
  ⟨.defect,
    [⟨(271081/1000000), (12047997/10000000), (10094711/10000000)⟩,
     ⟨(730059/5000000), (5960613/10000000), (1471239/2500000)⟩],
    .empty⟩

theorem checked212 : row212.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row213 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2690917/10000000), (747011/625000), (5059867/5000000)⟩,
     ⟨(1451793/10000000), (5913667/10000000), (5926943/10000000)⟩],
    .empty⟩

theorem checked213 : row213.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row214 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8347/31250), (11856239/10000000), (633971/625000)⟩,
     ⟨(1452469/10000000), (293327/500000), (46628/78125)⟩],
    .empty⟩

theorem checked214 : row214.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row215 : ProjectionRecord :=
  ⟨.defect,
    [⟨(530237/2000000), (11760191/10000000), (2541529/2500000)⟩,
     ⟨(725921/5000000), (1454809/2500000), (2998227/5000000)⟩],
    .empty⟩

theorem checked215 : row215.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row216 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1315677/5000000), (11664039/10000000), (10187471/10000000)⟩,
     ⟨(1450271/10000000), (5761287/10000000), (3007683/5000000)⟩],
    .empty⟩

theorem checked216 : row216.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row217 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2611551/10000000), (2891947/2500000), (10207601/10000000)⟩,
     ⟨(1448717/10000000), (5701579/10000000), (6033883/10000000)⟩],
    .empty⟩

theorem checked217 : row217.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row218 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1296117/5000000), (143413/125000), (10226819/10000000)⟩,
     ⟨(72369/500000), (564293/1000000), (3026209/5000000)⟩],
    .empty⟩

theorem checked218 : row218.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row219 : ProjectionRecord :=
  ⟨.defect,
    [⟨(517159/2000000), (11411497/10000000), (2055087/2000000)⟩,
     ⟨(364203/2500000), (5606501/10000000), (1216499/2000000)⟩],
    .empty⟩

theorem checked219 : row219.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row220 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2580107/10000000), (5681061/5000000), (10334179/10000000)⟩,
     ⟨(732517/5000000), (2785171/5000000), (1220543/2000000)⟩,
     ⟨(361357/2500000), (1361981/2500000), (2949289/5000000)⟩],
    .empty⟩

theorem checked220 : row220.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row221 : ProjectionRecord :=
  ⟨.live,
    [⟨(2574373/10000000), (5656081/5000000), (5195907/5000000)⟩,
     ⟨(368101/2500000), (1383531/2500000), (244643/400000)⟩,
     ⟨(1453371/10000000), (1082841/2000000), (369929/625000)⟩,
     ⟨(290611/2000000), (169121/312500), (5915163/10000000)⟩,
     ⟨(29061/200000), (676479/1250000), (59151/100000)⟩,
     ⟨(29061/200000), (5411831/10000000), (5915099/10000000)⟩,
     ⟨(29061/200000), (5411831/10000000), (5915099/10000000)⟩,
     ⟨(29061/200000), (5411831/10000000), (5915099/10000000)⟩],
    .live ⟨⟨(99821778119999999999/199821778140000000000), (100000000020000000001/197934018671250000000)⟩, ⟨(9991088907/10000000001), (158347214937/160000000016)⟩, ⟨(29061/200000), (5411831/10000000), (5915099/10000000)⟩⟩⟩

theorem checked221 : row221.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row222 : ProjectionRecord :=
  ⟨.live,
    [⟨(2568599/10000000), (1407703/1250000), (2608857/2500000)⟩,
     ⟨(1475593/10000000), (5497857/10000000), (6096367/10000000)⟩,
     ⟨(1460087/10000000), (1075991/2000000), (118579/200000)⟩,
     ⟨(58393/400000), (1075607/2000000), (5925881/10000000)⟩,
     ⟨(72991/500000), (2689001/5000000), (1481457/2500000)⟩,
     ⟨(72991/500000), (5378001/10000000), (5925827/10000000)⟩,
     ⟨(72991/500000), (5378001/10000000), (5925827/10000000)⟩,
     ⟨(72991/500000), (5378001/10000000), (5925827/10000000)⟩],
    .live ⟨⟨(99587307019999999999/199587307040000000000), (100000000020000000001/197699558151250000000)⟩, ⟨(9979365352/10000000001), (158159646521/160000000016)⟩, ⟨(72991/500000), (5378001/10000000), (5925827/10000000)⟩⟩⟩

theorem checked222 : row222.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row223 : ProjectionRecord :=
  ⟨.live,
    [⟨(1269797/5000000), (139671/125000), (10375963/10000000)⟩,
     ⟨(1472889/10000000), (2729101/5000000), (6034221/10000000)⟩,
     ⟨(1462049/10000000), (5345017/10000000), (5900001/10000000)⟩,
     ⟨(1461867/10000000), (1335903/2500000), (2948889/5000000)⟩,
     ⟨(182733/1250000), (1335897/2500000), (5897741/10000000)⟩,
     ⟨(182733/1250000), (1335897/2500000), (294887/500000)⟩,
     ⟨(182733/1250000), (1335897/2500000), (294887/500000)⟩,
     ⟨(182733/1250000), (1335897/2500000), (294887/500000)⟩],
    .live ⟨⟨(99368364019999999999/199368364040000000000), (100000000020000000001/197480625031250000000)⟩, ⟨(9968418202/10000000001), (157984500025/160000000016)⟩, ⟨(182733/1250000), (1335897/2500000), (294887/500000)⟩⟩⟩

theorem checked223 : row223.check Seed.band00.val.rho (Seed.band00.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed015 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row210, checked210⟩
  | ⟨1, _⟩ => ⟨row211, checked211⟩
  | ⟨2, _⟩ => ⟨row212, checked212⟩
  | ⟨3, _⟩ => ⟨row213, checked213⟩
  | ⟨4, _⟩ => ⟨row214, checked214⟩
  | ⟨5, _⟩ => ⟨row215, checked215⟩
  | ⟨6, _⟩ => ⟨row216, checked216⟩
  | ⟨7, _⟩ => ⟨row217, checked217⟩
  | ⟨8, _⟩ => ⟨row218, checked218⟩
  | ⟨9, _⟩ => ⟨row219, checked219⟩
  | ⟨10, _⟩ => ⟨row220, checked220⟩
  | ⟨11, _⟩ => ⟨row221, checked221⟩
  | ⟨12, _⟩ => ⟨row222, checked222⟩
  | ⟨13, _⟩ => ⟨row223, checked223⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
