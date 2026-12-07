module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4326 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1122393/1250000), (641261/312500), (14923661/10000000)⟩],
    .empty⟩

theorem checked4326 : row4326.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 0 := by decide +kernel

def row4327 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9186981/10000000), (20757107/10000000), (3092277/2000000)⟩],
    .empty⟩

theorem checked4327 : row4327.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 1 := by decide +kernel

def row4328 : ProjectionRecord :=
  ⟨.defect,
    [⟨(577643/625000), (20735293/10000000), (4028323/2500000)⟩],
    .empty⟩

theorem checked4328 : row4328.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 2 := by decide +kernel

def row4329 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2328233/2500000), (165673/80000), (16781429/10000000)⟩],
    .empty⟩

theorem checked4329 : row4329.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 3 := by decide +kernel

def row4330 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4660649/5000000), (10308549/5000000), (1738527/1000000)⟩],
    .empty⟩

theorem checked4330 : row4330.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 4 := by decide +kernel

def row4331 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9345903/10000000), (10260767/5000000), (3596723/2000000)⟩,
     ⟨(62893/100000), (11994071/10000000), (5750873/5000000)⟩],
    .empty⟩

theorem checked4331 : row4331.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 5 := by decide +kernel

def row4332 : ProjectionRecord :=
  ⟨.defect,
    [⟨(584947/625000), (816023/400000), (18550033/10000000)⟩,
     ⟨(3155087/5000000), (2355647/2000000), (11957853/10000000)⟩],
    .empty⟩

theorem checked4332 : row4332.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 6 := by decide +kernel

def row4333 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4669141/5000000), (5059057/2500000), (9531831/5000000)⟩,
     ⟨(1619719/2500000), (11549437/10000000), (12379213/10000000)⟩],
    .empty⟩

theorem checked4333 : row4333.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 7 := by decide +kernel

def row4334 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9306533/10000000), (2004683/1000000), (4885411/2500000)⟩,
     ⟨(1323717/2000000), (11310451/10000000), (12665857/10000000)⟩],
    .empty⟩

theorem checked4334 : row4334.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 8 := by decide +kernel

def row4335 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9269271/10000000), (4959147/2500000), (19986177/10000000)⟩,
     ⟨(6741369/10000000), (5534861/5000000), (12883483/10000000)⟩],
    .empty⟩

theorem checked4335 : row4335.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 9 := by decide +kernel

def row4336 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9457413/10000000), (19602323/10000000), (2549019/1250000)⟩,
     ⟨(68491/100000), (67877/62500), (6529827/5000000)⟩],
    .empty⟩

theorem checked4336 : row4336.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 10 := by decide +kernel

def row4337 : ProjectionRecord :=
  ⟨.live,
    [⟨(9636217/10000000), (604583/312500), (20760429/10000000)⟩,
     ⟨(6883731/10000000), (332603/312500), (13022789/10000000)⟩,
     ⟨(330519/500000), (10160453/10000000), (12038477/10000000)⟩,
     ⟨(6588951/10000000), (10114537/10000000), (11953473/10000000)⟩,
     ⟨(65873/100000), (5055421/5000000), (1493349/1250000)⟩,
     ⟨(1646793/2500000), (2022111/2000000), (2986569/2500000)⟩,
     ⟨(6587163/10000000), (10110533/10000000), (2986559/2500000)⟩,
     ⟨(3293581/5000000), (10110531/10000000), (11946233/10000000)⟩],
    .live ⟨⟨(68233871873847492551/166238642625000000000), (98004770751152507449/227510558502500000000)⟩, ⟨(33247728525/39598943572), (91004223401/79197887144)⟩, ⟨(3293581/5000000), (10110531/10000000), (11946233/10000000)⟩⟩⟩

theorem checked4337 : row4337.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 11 := by decide +kernel

def row4338 : ProjectionRecord :=
  ⟨.live,
    [⟨(9805067/10000000), (9536259/5000000), (21092179/10000000)⟩,
     ⟨(6892753/10000000), (651249/625000), (3227997/2500000)⟩,
     ⟨(3298909/5000000), (2478083/2500000), (11852859/10000000)⟩,
     ⟨(6573729/10000000), (9863829/10000000), (1469679/1250000)⟩,
     ⟨(6571803/10000000), (9859771/10000000), (2937411/2500000)⟩,
     ⟨(6571649/10000000), (2464861/2500000), (11749019/10000000)⟩,
     ⟨(1642909/2500000), (9859417/10000000), (11748969/10000000)⟩,
     ⟨(1314327/2000000), (1971883/2000000), (2349793/2000000)⟩],
    .live ⟨⟨(66666146653847492551/164670917405000000000), (748128021001164179/1724701227500000000)⟩, ⟨(32934183481/39598943572), (689880491/604564024)⟩, ⟨(1314327/2000000), (1971883/2000000), (2349793/2000000)⟩⟩⟩

theorem checked4338 : row4338.check Seed.band09.val.rho (Seed.band09.val.signs[21]'(by decide +kernel)) 12 := by decide +kernel

def row4339 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1241081/1250000), (9376717/5000000), (2670089/1250000)⟩,
     ⟨(6755647/10000000), (2035069/2000000), (12394913/10000000)⟩],
    .empty⟩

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

end Sharp.Eighteen.Projection
