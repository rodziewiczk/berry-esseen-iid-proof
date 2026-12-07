module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4256 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8024401/10000000), (305369/156250), (918987/500000)⟩],
    .empty⟩

theorem checked4256 : row4256.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row4257 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8019571/10000000), (9642453/5000000), (9389583/5000000)⟩],
    .empty⟩

theorem checked4257 : row4257.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row4258 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1001981/1250000), (18828739/10000000), (2393713/1250000)⟩],
    .empty⟩

theorem checked4258 : row4258.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row4259 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8211369/10000000), (18329847/10000000), (19428153/10000000)⟩],
    .empty⟩

theorem checked4259 : row4259.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row4260 : ProjectionRecord :=
  ⟨.defect,
    [⟨(261137/312500), (1779203/1000000), (9810109/5000000)⟩],
    .empty⟩

theorem checked4260 : row4260.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row4261 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4261029/5000000), (17278641/10000000), (9893659/5000000)⟩],
    .empty⟩

theorem checked4261 : row4261.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row4262 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4332663/5000000), (4191117/2500000), (19898163/10000000)⟩],
    .empty⟩

theorem checked4262 : row4262.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row4263 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4428487/5000000), (3281179/2000000), (10079843/5000000)⟩],
    .empty⟩

theorem checked4263 : row4263.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row4264 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9055137/10000000), (8068307/5000000), (10265873/5000000)⟩],
    .empty⟩

theorem checked4264 : row4264.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row4265 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9232737/10000000), (1584181/1000000), (20854983/10000000)⟩],
    .empty⟩

theorem checked4265 : row4265.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row4266 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4694031/5000000), (3880681/2500000), (21128667/10000000)⟩,
     ⟨(2557457/5000000), (821293/1000000), (2892183/2500000)⟩],
    .empty⟩

theorem checked4266 : row4266.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row4267 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9484271/10000000), (3787599/2500000), (21326283/10000000)⟩,
     ⟨(5127129/10000000), (1986423/2500000), (5736213/5000000)⟩],
    .empty⟩

theorem checked4267 : row4267.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row4268 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9591131/10000000), (14793777/10000000), (5374881/2500000)⟩,
     ⟨(1602/3125), (1918853/2500000), (453783/400000)⟩],
    .empty⟩

theorem checked4268 : row4268.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row4269 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9554797/10000000), (14390663/10000000), (21437543/10000000)⟩],
    .empty⟩

theorem checked4269 : row4269.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed304 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4256, checked4256⟩
  | ⟨1, _⟩ => ⟨row4257, checked4257⟩
  | ⟨2, _⟩ => ⟨row4258, checked4258⟩
  | ⟨3, _⟩ => ⟨row4259, checked4259⟩
  | ⟨4, _⟩ => ⟨row4260, checked4260⟩
  | ⟨5, _⟩ => ⟨row4261, checked4261⟩
  | ⟨6, _⟩ => ⟨row4262, checked4262⟩
  | ⟨7, _⟩ => ⟨row4263, checked4263⟩
  | ⟨8, _⟩ => ⟨row4264, checked4264⟩
  | ⟨9, _⟩ => ⟨row4265, checked4265⟩
  | ⟨10, _⟩ => ⟨row4266, checked4266⟩
  | ⟨11, _⟩ => ⟨row4267, checked4267⟩
  | ⟨12, _⟩ => ⟨row4268, checked4268⟩
  | ⟨13, _⟩ => ⟨row4269, checked4269⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
