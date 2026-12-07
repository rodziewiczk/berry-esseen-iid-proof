module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2296 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6542099/5000000), (8561259/5000000), (1867257/625000)⟩],
    .empty⟩

theorem checked2296 : row2296.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row2297 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13032173/10000000), (16891323/10000000), (3710101/1250000)⟩],
    .empty⟩

theorem checked2297 : row2297.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row2298 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12994449/10000000), (16620219/10000000), (58983/20000)⟩],
    .empty⟩

theorem checked2298 : row2298.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row2299 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6490517/5000000), (1637669/1000000), (29315667/10000000)⟩],
    .empty⟩

theorem checked2299 : row2299.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row2300 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3233051/2500000), (16106709/10000000), (5821829/2000000)⟩],
    .empty⟩

theorem checked2300 : row2300.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row2301 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12859627/10000000), (15820967/10000000), (14440463/5000000)⟩],
    .empty⟩

theorem checked2301 : row2301.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row2302 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12829439/10000000), (778951/500000), (14339973/5000000)⟩],
    .empty⟩

theorem checked2302 : row2302.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row2303 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12764641/10000000), (15316651/10000000), (7112403/2500000)⟩],
    .empty⟩

theorem checked2303 : row2303.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row2304 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6338859/5000000), (7522799/5000000), (5639873/2000000)⟩],
    .empty⟩

theorem checked2304 : row2304.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row2305 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6301461/5000000), (231097/156250), (2795447/1000000)⟩],
    .empty⟩

theorem checked2305 : row2305.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row2306 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2510327/2000000), (2912029/2000000), (27723321/10000000)⟩],
    .empty⟩

theorem checked2306 : row2306.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row2307 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12467/10000), (7153301/5000000), (27464489/10000000)⟩,
     ⟨(4348137/5000000), (10072791/10000000), (8429581/5000000)⟩],
    .empty⟩

theorem checked2307 : row2307.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row2308 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3081487/2500000), (3510207/2500000), (27113889/10000000)⟩,
     ⟨(8639427/10000000), (1237371/1250000), (16650147/10000000)⟩],
    .empty⟩

theorem checked2308 : row2308.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row2309 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(6032791/5000000), (13789771/10000000), (5299571/2000000)⟩],
    .empty⟩

theorem checked2309 : row2309.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed164 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[4]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2296, checked2296⟩
  | ⟨1, _⟩ => ⟨row2297, checked2297⟩
  | ⟨2, _⟩ => ⟨row2298, checked2298⟩
  | ⟨3, _⟩ => ⟨row2299, checked2299⟩
  | ⟨4, _⟩ => ⟨row2300, checked2300⟩
  | ⟨5, _⟩ => ⟨row2301, checked2301⟩
  | ⟨6, _⟩ => ⟨row2302, checked2302⟩
  | ⟨7, _⟩ => ⟨row2303, checked2303⟩
  | ⟨8, _⟩ => ⟨row2304, checked2304⟩
  | ⟨9, _⟩ => ⟨row2305, checked2305⟩
  | ⟨10, _⟩ => ⟨row2306, checked2306⟩
  | ⟨11, _⟩ => ⟨row2307, checked2307⟩
  | ⟨12, _⟩ => ⟨row2308, checked2308⟩
  | ⟨13, _⟩ => ⟨row2309, checked2309⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
