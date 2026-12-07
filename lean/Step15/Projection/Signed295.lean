module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4130 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17514861/10000000), (20935969/10000000), (16792279/5000000)⟩],
    .empty⟩

theorem checked4130 : row4130.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row4131 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17511617/10000000), (32643/16000), (16629319/5000000)⟩],
    .empty⟩

theorem checked4131 : row4131.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row4132 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8740793/5000000), (993321/500000), (6579931/2000000)⟩],
    .empty⟩

theorem checked4132 : row4132.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row4133 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3483967/2000000), (19326363/10000000), (8126573/2500000)⟩],
    .empty⟩

theorem checked4133 : row4133.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row4134 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17292123/10000000), (18756881/10000000), (8014919/2500000)⟩],
    .empty⟩

theorem checked4134 : row4134.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row4135 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17184829/10000000), (18221711/10000000), (15806347/5000000)⟩],
    .empty⟩

theorem checked4135 : row4135.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row4136 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8504531/5000000), (17655713/10000000), (31113601/10000000)⟩],
    .empty⟩

theorem checked4136 : row4136.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row4137 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16853941/10000000), (17124061/10000000), (3827013/1250000)⟩,
     ⟨(69617/62500), (2944169/2500000), (9599543/5000000)⟩],
    .empty⟩

theorem checked4137 : row4137.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row4138 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16633531/10000000), (4144539/2500000), (30070419/10000000)⟩,
     ⟨(2204681/2000000), (712691/625000), (18813469/10000000)⟩],
    .empty⟩

theorem checked4138 : row4138.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row4139 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16392813/10000000), (320813/200000), (29503789/10000000)⟩,
     ⟨(43577/40000), (2206179/2000000), (9203479/5000000)⟩],
    .empty⟩

theorem checked4139 : row4139.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row4140 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3226579/2000000), (15507227/10000000), (7229369/2500000)⟩,
     ⟨(10752109/10000000), (10661057/10000000), (3596131/2000000)⟩],
    .empty⟩

theorem checked4140 : row4140.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row4141 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15858111/10000000), (14980683/10000000), (5662909/2000000)⟩,
     ⟨(10598397/10000000), (1286833/1250000), (17536667/10000000)⟩],
    .empty⟩

theorem checked4141 : row4141.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row4142 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7764871/5000000), (1807131/1250000), (27638281/10000000)⟩,
     ⟨(10413427/10000000), (9928701/10000000), (8512687/5000000)⟩],
    .empty⟩

theorem checked4142 : row4142.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row4143 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1477693/1000000), (13914989/10000000), (26302449/10000000)⟩],
    .empty⟩

theorem checked4143 : row4143.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed295 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4130, checked4130⟩
  | ⟨1, _⟩ => ⟨row4131, checked4131⟩
  | ⟨2, _⟩ => ⟨row4132, checked4132⟩
  | ⟨3, _⟩ => ⟨row4133, checked4133⟩
  | ⟨4, _⟩ => ⟨row4134, checked4134⟩
  | ⟨5, _⟩ => ⟨row4135, checked4135⟩
  | ⟨6, _⟩ => ⟨row4136, checked4136⟩
  | ⟨7, _⟩ => ⟨row4137, checked4137⟩
  | ⟨8, _⟩ => ⟨row4138, checked4138⟩
  | ⟨9, _⟩ => ⟨row4139, checked4139⟩
  | ⟨10, _⟩ => ⟨row4140, checked4140⟩
  | ⟨11, _⟩ => ⟨row4141, checked4141⟩
  | ⟨12, _⟩ => ⟨row4142, checked4142⟩
  | ⟨13, _⟩ => ⟨row4143, checked4143⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
