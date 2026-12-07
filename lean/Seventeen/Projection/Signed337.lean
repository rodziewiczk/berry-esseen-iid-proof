module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4718 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8544111/10000000), (10164789/5000000), (912249/500000)⟩],
    .empty⟩

theorem checked4718 : row4718.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row4719 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8599943/10000000), (2518723/1250000), (9377067/5000000)⟩],
    .empty⟩

theorem checked4719 : row4719.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row4720 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8540597/10000000), (4920571/2500000), (9598547/5000000)⟩],
    .empty⟩

theorem checked4720 : row4720.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row4721 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2127651/2500000), (19172849/10000000), (9772829/5000000)⟩],
    .empty⟩

theorem checked4721 : row4721.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row4722 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8718113/10000000), (18654407/10000000), (1239577/625000)⟩],
    .empty⟩

theorem checked4722 : row4722.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row4723 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4452617/5000000), (1813101/1000000), (20056301/10000000)⟩],
    .empty⟩

theorem checked4723 : row4723.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row4724 : ProjectionRecord :=
  ⟨.defect,
    [⟨(57359/62500), (17799957/10000000), (20446459/10000000)⟩],
    .empty⟩

theorem checked4724 : row4724.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row4725 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9458399/10000000), (3516489/2000000), (20963809/10000000)⟩],
    .empty⟩

theorem checked4725 : row4725.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row4726 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9687427/10000000), (8653749/5000000), (10701937/5000000)⟩],
    .empty⟩

theorem checked4726 : row4726.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row4727 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9927809/10000000), (17030049/10000000), (10907243/5000000)⟩],
    .empty⟩

theorem checked4727 : row4727.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row4728 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5055539/5000000), (16697303/10000000), (22146027/10000000)⟩,
     ⟨(5874071/10000000), (1807797/2000000), (3138869/2500000)⟩],
    .empty⟩

theorem checked4728 : row4728.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row4729 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10268431/10000000), (16337741/10000000), (11211069/5000000)⟩,
     ⟨(2940041/5000000), (8757161/10000000), (2487759/2000000)⟩],
    .empty⟩

theorem checked4729 : row4729.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row4730 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5182623/5000000), (15925413/10000000), (180949/80000)⟩,
     ⟨(1172851/2000000), (4232057/5000000), (12266389/10000000)⟩],
    .empty⟩

theorem checked4730 : row4730.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row4731 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(10414859/10000000), (7762303/5000000), (4536297/2000000)⟩],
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

end Sharp.Seventeen.Projection
