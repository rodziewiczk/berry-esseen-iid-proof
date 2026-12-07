module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4242 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4351191/5000000), (19603787/10000000), (19703869/10000000)⟩],
    .empty⟩

theorem checked4242 : row4242.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row4243 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8908133/10000000), (4852739/2500000), (20055559/10000000)⟩],
    .empty⟩

theorem checked4243 : row4243.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row4244 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4565459/5000000), (4726791/2500000), (1017053/500000)⟩],
    .empty⟩

theorem checked4244 : row4244.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row4245 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2334203/2500000), (18393531/10000000), (20565713/10000000)⟩],
    .empty⟩

theorem checked4245 : row4245.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row4246 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9482499/10000000), (17839397/10000000), (20701701/10000000)⟩],
    .empty⟩

theorem checked4246 : row4246.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row4247 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9651197/10000000), (8656879/5000000), (10407343/5000000)⟩],
    .empty⟩

theorem checked4247 : row4247.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row4248 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9750413/10000000), (16746189/10000000), (1302539/625000)⟩],
    .empty⟩

theorem checked4248 : row4248.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row4249 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9824443/10000000), (647257/400000), (10407771/5000000)⟩],
    .empty⟩

theorem checked4249 : row4249.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row4250 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2485659/2500000), (15756327/10000000), (4187833/2000000)⟩],
    .empty⟩

theorem checked4250 : row4250.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row4251 : ProjectionRecord :=
  ⟨.defect,
    [⟨(40463/40000), (15457217/10000000), (1326399/625000)⟩],
    .empty⟩

theorem checked4251 : row4251.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row4252 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5111833/5000000), (15102527/10000000), (21428387/10000000)⟩,
     ⟨(345711/625000), (1626743/2000000), (11832843/10000000)⟩],
    .empty⟩

theorem checked4252 : row4252.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row4253 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5172723/5000000), (14765711/10000000), (21611823/10000000)⟩,
     ⟨(2774737/5000000), (7866009/10000000), (5874357/5000000)⟩],
    .empty⟩

theorem checked4253 : row4253.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row4254 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10400197/10000000), (14381517/10000000), (10858897/5000000)⟩,
     ⟨(5546621/10000000), (3794011/5000000), (11615273/10000000)⟩],
    .empty⟩

theorem checked4254 : row4254.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row4255 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(10192051/10000000), (2795101/2000000), (5335663/2500000)⟩],
    .empty⟩

theorem checked4255 : row4255.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed303 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4242, checked4242⟩
  | ⟨1, _⟩ => ⟨row4243, checked4243⟩
  | ⟨2, _⟩ => ⟨row4244, checked4244⟩
  | ⟨3, _⟩ => ⟨row4245, checked4245⟩
  | ⟨4, _⟩ => ⟨row4246, checked4246⟩
  | ⟨5, _⟩ => ⟨row4247, checked4247⟩
  | ⟨6, _⟩ => ⟨row4248, checked4248⟩
  | ⟨7, _⟩ => ⟨row4249, checked4249⟩
  | ⟨8, _⟩ => ⟨row4250, checked4250⟩
  | ⟨9, _⟩ => ⟨row4251, checked4251⟩
  | ⟨10, _⟩ => ⟨row4252, checked4252⟩
  | ⟨11, _⟩ => ⟨row4253, checked4253⟩
  | ⟨12, _⟩ => ⟨row4254, checked4254⟩
  | ⟨13, _⟩ => ⟨row4255, checked4255⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
