module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4088 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1307863/625000), (20071967/10000000), (38564251/10000000)⟩],
    .empty⟩

theorem checked4088 : row4088.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row4089 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2083539/1000000), (491573/250000), (7624993/2000000)⟩],
    .empty⟩

theorem checked4089 : row4089.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row4090 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5180929/2500000), (481263/250000), (37668281/10000000)⟩],
    .empty⟩

theorem checked4090 : row4090.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row4091 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20561133/10000000), (18813261/10000000), (18588889/5000000)⟩],
    .empty⟩

theorem checked4091 : row4091.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row4092 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10209371/5000000), (18402893/10000000), (36694591/10000000)⟩,
     ⟨(2752319/2000000), (13633629/10000000), (23555057/10000000)⟩],
    .empty⟩

theorem checked4092 : row4092.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row4093 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20265821/10000000), (2249609/1250000), (7240289/2000000)⟩,
     ⟨(547263/400000), (13330019/10000000), (724857/312500)⟩],
    .empty⟩

theorem checked4093 : row4093.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row4094 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10027909/5000000), (4391049/2500000), (3567231/1000000)⟩,
     ⟨(6790867/5000000), (6510241/5000000), (4560843/2000000)⟩],
    .empty⟩

theorem checked4094 : row4094.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row4095 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9937417/5000000), (17175479/10000000), (17578151/5000000)⟩,
     ⟨(6740631/5000000), (39743/31250), (22421961/10000000)⟩],
    .empty⟩

theorem checked4095 : row4095.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row4096 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9819601/5000000), (16759879/10000000), (4325791/1250000)⟩,
     ⟨(3341343/2500000), (12412401/10000000), (687893/312500)⟩],
    .empty⟩

theorem checked4096 : row4096.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row4097 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19392101/10000000), (16347121/10000000), (17023519/5000000)⟩,
     ⟨(13239961/10000000), (12108213/10000000), (21593943/10000000)⟩],
    .empty⟩

theorem checked4097 : row4097.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row4098 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19134121/10000000), (7968727/5000000), (33478939/10000000)⟩,
     ⟨(13107151/10000000), (11806541/10000000), (2645951/1250000)⟩],
    .empty⟩

theorem checked4098 : row4098.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row4099 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1179117/625000), (15531127/10000000), (16451263/5000000)⟩,
     ⟨(6492081/5000000), (11507673/10000000), (83079/40000)⟩],
    .empty⟩

theorem checked4099 : row4099.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row4100 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9213227/5000000), (605207/400000), (16033033/5000000)⟩,
     ⟨(638381/500000), (2797273/2500000), (20169471/10000000)⟩],
    .empty⟩

theorem checked4100 : row4100.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row4101 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(17743717/10000000), (7363727/5000000), (6170523/2000000)⟩],
    .empty⟩

theorem checked4101 : row4101.check Seed.band09.val.rho (Seed.band09.val.signs[4]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed292 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[4]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4088, checked4088⟩
  | ⟨1, _⟩ => ⟨row4089, checked4089⟩
  | ⟨2, _⟩ => ⟨row4090, checked4090⟩
  | ⟨3, _⟩ => ⟨row4091, checked4091⟩
  | ⟨4, _⟩ => ⟨row4092, checked4092⟩
  | ⟨5, _⟩ => ⟨row4093, checked4093⟩
  | ⟨6, _⟩ => ⟨row4094, checked4094⟩
  | ⟨7, _⟩ => ⟨row4095, checked4095⟩
  | ⟨8, _⟩ => ⟨row4096, checked4096⟩
  | ⟨9, _⟩ => ⟨row4097, checked4097⟩
  | ⟨10, _⟩ => ⟨row4098, checked4098⟩
  | ⟨11, _⟩ => ⟨row4099, checked4099⟩
  | ⟨12, _⟩ => ⟨row4100, checked4100⟩
  | ⟨13, _⟩ => ⟨row4101, checked4101⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
