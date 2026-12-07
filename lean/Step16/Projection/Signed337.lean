module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4718 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9280373/10000000), (20484991/10000000), (9203591/5000000)⟩],
    .empty⟩

theorem checked4718 : row4718.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row4719 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4672759/5000000), (20307231/10000000), (472907/250000)⟩],
    .empty⟩

theorem checked4719 : row4719.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row4720 : ProjectionRecord :=
  ⟨.defect,
    [⟨(928809/1000000), (19842787/10000000), (4839819/2500000)⟩],
    .empty⟩

theorem checked4720 : row4720.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row4721 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9253863/10000000), (3866869/2000000), (3941169/2000000)⟩],
    .empty⟩

theorem checked4721 : row4721.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row4722 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4738907/5000000), (18817529/10000000), (4998037/2500000)⟩],
    .empty⟩

theorem checked4722 : row4722.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row4723 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9679321/10000000), (9147617/5000000), (20213577/10000000)⟩],
    .empty⟩

theorem checked4723 : row4723.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row4724 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9972667/10000000), (17966371/10000000), (20603273/10000000)⟩],
    .empty⟩

theorem checked4724 : row4724.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row4725 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12843/12500), (8875663/5000000), (2112041/1000000)⟩],
    .empty⟩

theorem checked4725 : row4725.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row4726 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5259153/5000000), (8738637/5000000), (21558873/10000000)⟩],
    .empty⟩

theorem checked4726 : row4726.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row4727 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10776811/10000000), (1720237/1000000), (10984779/5000000)⟩,
     ⟨(1586893/2500000), (29517/31250), (1609433/1250000)⟩],
    .empty⟩

theorem checked4727 : row4727.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row4728 : ProjectionRecord :=
  ⟨.defect,
    [⟨(219439/200000), (4217639/2500000), (22299803/10000000)⟩,
     ⟨(6380409/10000000), (9173027/10000000), (3204427/2500000)⟩],
    .empty⟩

theorem checked4728 : row4728.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row4729 : ProjectionRecord :=
  ⟨.defect,
    [⟨(445579/400000), (206399/125000), (22574777/10000000)⟩,
     ⟨(3196751/5000000), (889033/1000000), (12715951/10000000)⟩],
    .empty⟩

theorem checked4729 : row4729.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row4730 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11239989/10000000), (16098853/10000000), (22768793/10000000)⟩,
     ⟨(319119/500000), (1074437/1250000), (12557267/10000000)⟩],
    .empty⟩

theorem checked4730 : row4730.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row4731 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5646399/5000000), (15693261/10000000), (11415597/5000000)⟩,
     ⟨(3146953/5000000), (8289889/10000000), (12206769/10000000)⟩],
    .empty⟩

theorem checked4731 : row4731.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed337 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[17]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4718, checked4718⟩
  | ⟨1, _⟩ => ⟨row4719, checked4719⟩
  | ⟨2, _⟩ => ⟨row4720, checked4720⟩
  | ⟨3, _⟩ => ⟨row4721, checked4721⟩
  | ⟨4, _⟩ => ⟨row4722, checked4722⟩
  | ⟨5, _⟩ => ⟨row4723, checked4723⟩
  | ⟨6, _⟩ => ⟨row4724, checked4724⟩
  | ⟨7, _⟩ => ⟨row4725, checked4725⟩
  | ⟨8, _⟩ => ⟨row4726, checked4726⟩
  | ⟨9, _⟩ => ⟨row4727, checked4727⟩
  | ⟨10, _⟩ => ⟨row4728, checked4728⟩
  | ⟨11, _⟩ => ⟨row4729, checked4729⟩
  | ⟨12, _⟩ => ⟨row4730, checked4730⟩
  | ⟨13, _⟩ => ⟨row4731, checked4731⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
