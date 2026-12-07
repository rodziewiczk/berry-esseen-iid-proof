module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4592 : ProjectionRecord :=
  ⟨.defect,
    [⟨(414547/250000), (671489/312500), (16622379/5000000)⟩],
    .empty⟩

theorem checked4592 : row4592.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row4593 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4167489/2500000), (2093283/1000000), (16495279/5000000)⟩],
    .empty⟩

theorem checked4593 : row4593.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row4594 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3336401/2000000), (20340121/10000000), (3266433/1000000)⟩],
    .empty⟩

theorem checked4594 : row4594.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row4595 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16667213/10000000), (3949687/2000000), (807503/250000)⟩],
    .empty⟩

theorem checked4595 : row4595.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row4596 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8310339/5000000), (19154707/10000000), (31897091/10000000)⟩],
    .empty⟩

theorem checked4596 : row4596.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row4597 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4125317/2500000), (18528463/10000000), (1571609/500000)⟩],
    .empty⟩

theorem checked4597 : row4597.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row4598 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16389149/10000000), (448267/250000), (30956227/10000000)⟩],
    .empty⟩

theorem checked4598 : row4598.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row4599 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16216151/10000000), (17310227/10000000), (7607309/2500000)⟩],
    .empty⟩

theorem checked4599 : row4599.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row4600 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8005893/5000000), (16708099/10000000), (933453/312500)⟩],
    .empty⟩

theorem checked4600 : row4600.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row4601 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1972719/1250000), (1611099/1000000), (14642269/5000000)⟩],
    .empty⟩

theorem checked4601 : row4601.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row4602 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7763717/5000000), (7758931/5000000), (28673117/10000000)⟩],
    .empty⟩

theorem checked4602 : row4602.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row4603 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15250337/10000000), (14929647/10000000), (175237/62500)⟩],
    .empty⟩

theorem checked4603 : row4603.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row4604 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(14919169/10000000), (7161849/5000000), (13680399/5000000)⟩],
    .empty⟩

theorem checked4604 : row4604.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row4605 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14175117/10000000), (2749713/2000000), (259677/100000)⟩],
    .empty⟩

theorem checked4605 : row4605.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed328 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4592, checked4592⟩
  | ⟨1, _⟩ => ⟨row4593, checked4593⟩
  | ⟨2, _⟩ => ⟨row4594, checked4594⟩
  | ⟨3, _⟩ => ⟨row4595, checked4595⟩
  | ⟨4, _⟩ => ⟨row4596, checked4596⟩
  | ⟨5, _⟩ => ⟨row4597, checked4597⟩
  | ⟨6, _⟩ => ⟨row4598, checked4598⟩
  | ⟨7, _⟩ => ⟨row4599, checked4599⟩
  | ⟨8, _⟩ => ⟨row4600, checked4600⟩
  | ⟨9, _⟩ => ⟨row4601, checked4601⟩
  | ⟨10, _⟩ => ⟨row4602, checked4602⟩
  | ⟨11, _⟩ => ⟨row4603, checked4603⟩
  | ⟨12, _⟩ => ⟨row4604, checked4604⟩
  | ⟨13, _⟩ => ⟨row4605, checked4605⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
