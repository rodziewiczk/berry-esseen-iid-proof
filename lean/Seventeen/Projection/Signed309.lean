module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4326 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4823187/5000000), (20619677/10000000), (3005849/2000000)⟩],
    .empty⟩

theorem checked4326 : row4326.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 0 := by decide +kernel

def row4327 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9870703/10000000), (2085761/1000000), (3113639/2000000)⟩],
    .empty⟩

theorem checked4327 : row4327.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 1 := by decide +kernel

def row4328 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9933613/10000000), (10419393/5000000), (16222187/10000000)⟩],
    .empty⟩

theorem checked4328 : row4328.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 2 := by decide +kernel

def row4329 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2002927/2000000), (162632/78125), (8448659/5000000)⟩],
    .empty⟩

theorem checked4329 : row4329.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 3 := by decide +kernel

def row4330 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10026109/10000000), (647713/312500), (8750917/5000000)⟩,
     ⟨(6739507/10000000), (2464727/2000000), (1404009/1250000)⟩],
    .empty⟩

theorem checked4330 : row4330.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 4 := by decide +kernel

def row4331 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2514163/2500000), (20634491/10000000), (4525529/2500000)⟩,
     ⟨(1683787/2500000), (24241/20000), (11725129/10000000)⟩],
    .empty⟩

theorem checked4331 : row4331.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 5 := by decide +kernel

def row4332 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10074687/10000000), (5129119/2500000), (18670077/10000000)⟩,
     ⟨(3392639/5000000), (1190481/1000000), (6094633/5000000)⟩],
    .empty⟩

theorem checked4332 : row4332.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 6 := by decide +kernel

def row4333 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10055191/10000000), (4070849/2000000), (4796087/2500000)⟩,
     ⟨(1743149/2500000), (5837849/5000000), (12617049/10000000)⟩],
    .empty⟩

theorem checked4333 : row4333.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 7 := by decide +kernel

def row4334 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2004721/2000000), (20166613/10000000), (1966259/1000000)⟩,
     ⟨(222753/312500), (2858983/2500000), (6455333/5000000)⟩],
    .empty⟩

theorem checked4334 : row4334.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 8 := by decide +kernel

def row4335 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4993359/5000000), (19958577/10000000), (20107817/10000000)⟩,
     ⟨(1816457/2500000), (2238961/2000000), (821051/625000)⟩],
    .empty⟩

theorem checked4335 : row4335.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 9 := by decide +kernel

def row4336 : ProjectionRecord :=
  ⟨.live,
    [⟨(636527/625000), (19726139/10000000), (20514111/10000000)⟩,
     ⟨(18479/25000), (2197419/2000000), (6666487/5000000)⟩,
     ⟨(221699/312500), (419899/400000), (30877/25000)⟩,
     ⟨(7069261/10000000), (10446851/10000000), (6129643/5000000)⟩,
     ⟨(7067177/10000000), (10442457/10000000), (2450307/2000000)⟩,
     ⟨(1413401/2000000), (1044209/1000000), (1225089/1000000)⟩,
     ⟨(706699/1000000), (10442059/10000000), (3062709/2500000)⟩,
     ⟨(7066989/10000000), (10442057/10000000), (765677/625000)⟩],
    .live ⟨⟨(68264371633847492551/166269142385000000000), (98004770751152507449/227541192822500000000)⟩, ⟨(33253828477/39598943572), (91016477129/79197887144)⟩, ⟨(7066989/10000000), (10442057/10000000), (765677/625000)⟩⟩⟩

theorem checked4336 : row4336.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 10 := by decide +kernel

def row4337 : ProjectionRecord :=
  ⟨.live,
    [⟨(10375969/10000000), (9736163/5000000), (20882751/10000000)⟩,
     ⟨(7441231/10000000), (10772039/10000000), (6661993/5000000)⟩,
     ⟨(354959/500000), (10257803/10000000), (12218841/10000000)⟩,
     ⟨(3534323/5000000), (5100507/5000000), (3027321/2500000)⟩,
     ⟨(7065983/10000000), (318619/312500), (1512439/1250000)⟩,
     ⟨(7065751/10000000), (203907/200000), (12098657/10000000)⟩,
     ⟨(7065731/10000000), (1019531/1000000), (12098583/10000000)⟩,
     ⟨(706573/1000000), (10195307/10000000), (756161/625000)⟩],
    .live ⟨⟨(66649467013847492551/164654237765000000000), (98004770751152507449/225919106382500000000)⟩, ⟨(32930847553/39598943572), (90367642553/79197887144)⟩, ⟨(706573/1000000), (10195307/10000000), (756161/625000)⟩⟩⟩

theorem checked4337 : row4337.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 11 := by decide +kernel

def row4338 : ProjectionRecord :=
  ⟨.live,
    [⟨(2111511/2000000), (9600251/5000000), (10607669/5000000)⟩,
     ⟨(3703939/5000000), (10550917/10000000), (1309389/1000000)⟩,
     ⟨(7085039/10000000), (10002037/10000000), (12027757/10000000)⟩,
     ⟨(3527447/5000000), (1989799/2000000), (2979879/2500000)⟩,
     ⟨(7052149/10000000), (9943963/10000000), (476379/400000)⟩,
     ⟨(70519/100000), (9943501/10000000), (11908559/10000000)⟩,
     ⟨(7051877/10000000), (9943459/10000000), (476339/400000)⟩,
     ⟨(11283/16000), (310733/312500), (2977117/2500000)⟩],
    .live ⟨⟨(65063526233847492551/163068296985000000000), (98004770751152507449/224325997222500000000)⟩, ⟨(32613659397/39598943572), (89730398889/79197887144)⟩, ⟨(11283/16000), (310733/312500), (2977117/2500000)⟩⟩⟩

theorem checked4338 : row4338.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 12 := by decide +kernel

def row4339 : ProjectionRecord :=
  ⟨.live,
    [⟨(10688531/10000000), (18881979/10000000), (1342691/625000)⟩,
     ⟨(7244067/10000000), (1029261/1000000), (12570823/10000000)⟩,
     ⟨(140897/200000), (4862449/5000000), (11755837/10000000)⟩,
     ⟨(1405117/2000000), (9689433/10000000), (11683377/10000000)⟩,
     ⟨(7023769/10000000), (4843111/5000000), (5838317/5000000)⟩,
     ⟨(3511799/5000000), (4842961/5000000), (5838001/5000000)⟩,
     ⟨(3511791/5000000), (4842947/5000000), (5837971/5000000)⟩,
     ⟨(7023581/10000000), (9685891/10000000), (11675937/10000000)⟩],
    .live ⟨⟨(63513489073847492551/161518259825000000000), (98004770751152507449/222768840762500000000)⟩, ⟨(32303651965/39598943572), (89107536305/79197887144)⟩, ⟨(7023581/10000000), (9685891/10000000), (11675937/10000000)⟩⟩⟩

theorem checked4339 : row4339.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed309 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[21]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4326, checked4326⟩
  | ⟨1, _⟩ => ⟨row4327, checked4327⟩
  | ⟨2, _⟩ => ⟨row4328, checked4328⟩
  | ⟨3, _⟩ => ⟨row4329, checked4329⟩
  | ⟨4, _⟩ => ⟨row4330, checked4330⟩
  | ⟨5, _⟩ => ⟨row4331, checked4331⟩
  | ⟨6, _⟩ => ⟨row4332, checked4332⟩
  | ⟨7, _⟩ => ⟨row4333, checked4333⟩
  | ⟨8, _⟩ => ⟨row4334, checked4334⟩
  | ⟨9, _⟩ => ⟨row4335, checked4335⟩
  | ⟨10, _⟩ => ⟨row4336, checked4336⟩
  | ⟨11, _⟩ => ⟨row4337, checked4337⟩
  | ⟨12, _⟩ => ⟨row4338, checked4338⟩
  | ⟨13, _⟩ => ⟨row4339, checked4339⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
