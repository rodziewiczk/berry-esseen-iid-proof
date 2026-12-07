module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4550 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2355341/1250000), (2604401/1250000), (38599619/10000000)⟩],
    .empty⟩

theorem checked4550 : row4550.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row4551 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4682633/2500000), (10157661/5000000), (38076983/10000000)⟩],
    .empty⟩

theorem checked4551 : row4551.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row4552 : ProjectionRecord :=
  ⟨.defect,
    [⟨(931681/500000), (19825429/10000000), (2347249/625000)⟩],
    .empty⟩

theorem checked4552 : row4552.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row4553 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3695797/2000000), (2413301/1250000), (288994/78125)⟩],
    .empty⟩

theorem checked4553 : row4553.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row4554 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18336429/10000000), (18814437/10000000), (7285499/2000000)⟩],
    .empty⟩

theorem checked4554 : row4554.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row4555 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18145689/10000000), (3660221/2000000), (559807/156250)⟩],
    .empty⟩

theorem checked4555 : row4555.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row4556 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17933363/10000000), (3558489/2000000), (1760449/500000)⟩],
    .empty⟩

theorem checked4556 : row4556.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row4557 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17703769/10000000), (1081209/625000), (34574667/10000000)⟩],
    .empty⟩

theorem checked4557 : row4557.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row4558 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17457821/10000000), (1680907/1000000), (3392569/1000000)⟩],
    .empty⟩

theorem checked4558 : row4558.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row4559 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8598241/5000000), (8161049/5000000), (16631497/5000000)⟩],
    .empty⟩

theorem checked4559 : row4559.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row4560 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1692283/1000000), (7920229/5000000), (4073597/1250000)⟩],
    .empty⟩

theorem checked4560 : row4560.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row4561 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16603267/10000000), (15338671/10000000), (31882419/10000000)⟩],
    .empty⟩

theorem checked4561 : row4561.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row4562 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16144739/10000000), (7433061/5000000), (30914199/10000000)⟩],
    .empty⟩

theorem checked4562 : row4562.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row4563 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7692219/5000000), (7187989/5000000), (7362437/2500000)⟩],
    .empty⟩

theorem checked4563 : row4563.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed325 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4550, checked4550⟩
  | ⟨1, _⟩ => ⟨row4551, checked4551⟩
  | ⟨2, _⟩ => ⟨row4552, checked4552⟩
  | ⟨3, _⟩ => ⟨row4553, checked4553⟩
  | ⟨4, _⟩ => ⟨row4554, checked4554⟩
  | ⟨5, _⟩ => ⟨row4555, checked4555⟩
  | ⟨6, _⟩ => ⟨row4556, checked4556⟩
  | ⟨7, _⟩ => ⟨row4557, checked4557⟩
  | ⟨8, _⟩ => ⟨row4558, checked4558⟩
  | ⟨9, _⟩ => ⟨row4559, checked4559⟩
  | ⟨10, _⟩ => ⟨row4560, checked4560⟩
  | ⟨11, _⟩ => ⟨row4561, checked4561⟩
  | ⟨12, _⟩ => ⟨row4562, checked4562⟩
  | ⟨13, _⟩ => ⟨row4563, checked4563⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
