module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4718 : ProjectionRecord :=
  ⟨.defect,
    [⟨(643743/625000), (20909117/10000000), (293047/156250)⟩],
    .empty⟩

theorem checked4718 : row4718.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row4719 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10363029/10000000), (4139681/2000000), (9626039/5000000)⟩],
    .empty⟩

theorem checked4719 : row4719.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row4720 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5146849/5000000), (5053059/2500000), (307489/156250)⟩],
    .empty⟩

theorem checked4720 : row4720.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row4721 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5115111/5000000), (19689163/10000000), (400319/200000)⟩],
    .empty⟩

theorem checked4721 : row4721.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row4722 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1046491/1000000), (9575977/5000000), (20285613/10000000)⟩],
    .empty⟩

theorem checked4722 : row4722.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row4723 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10686257/10000000), (93093/50000), (10249347/5000000)⟩],
    .empty⟩

theorem checked4723 : row4723.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row4724 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1099463/1000000), (18273269/10000000), (20874033/10000000)⟩],
    .empty⟩

theorem checked4724 : row4724.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row4725 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11273553/10000000), (18018239/10000000), (21354443/10000000)⟩,
     ⟨(1330941/2000000), (5078733/5000000), (6393973/5000000)⟩],
    .empty⟩

theorem checked4725 : row4725.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row4726 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11574061/10000000), (3552731/2000000), (10905393/5000000)⟩,
     ⟨(3429909/5000000), (198119/200000), (13120971/10000000)⟩],
    .empty⟩

theorem checked4726 : row4726.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row4727 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2361223/2000000), (872499/500000), (22186149/10000000)⟩,
     ⟨(695459/1000000), (2409339/2500000), (1319167/1000000)⟩],
    .empty⟩

theorem checked4727 : row4727.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row4728 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12010753/10000000), (4277203/2500000), (5626887/2500000)⟩,
     ⟨(6998721/10000000), (1169659/1250000), (65757/50000)⟩],
    .empty⟩

theorem checked4728 : row4728.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row4729 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6092943/5000000), (16741613/10000000), (5693553/2500000)⟩,
     ⟨(7021903/10000000), (9067111/10000000), (6534057/5000000)⟩],
    .empty⟩

theorem checked4729 : row4729.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row4730 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12286291/10000000), (16318911/10000000), (1147939/500000)⟩,
     ⟨(1754503/2500000), (4382227/5000000), (12926481/10000000)⟩],
    .empty⟩

theorem checked4730 : row4730.check Seed.band10.val.rho (Seed.band10.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row4731 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6172149/5000000), (7952257/5000000), (460469/200000)⟩,
     ⟨(27531/40000), (8451927/10000000), (12486787/10000000)⟩],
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

end Sharp.Step15.Projection
