module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3220 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3451331/2500000), (18912581/10000000), (31234077/10000000)⟩],
    .empty⟩

theorem checked3220 : row3220.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row3221 : ProjectionRecord :=
  ⟨.defect,
    [⟨(215489/156250), (4628817/2500000), (15495487/5000000)⟩],
    .empty⟩

theorem checked3221 : row3221.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row3222 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13763499/10000000), (9051823/5000000), (7681681/2500000)⟩],
    .empty⟩

theorem checked3222 : row3222.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row3223 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13753637/10000000), (17719867/10000000), (30464893/10000000)⟩],
    .empty⟩

theorem checked3223 : row3223.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row3224 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6848111/5000000), (17306341/10000000), (241273/80000)⟩],
    .empty⟩

theorem checked3224 : row3224.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row3225 : ProjectionRecord :=
  ⟨.defect,
    [⟨(545117/400000), (4223891/2500000), (14918271/5000000)⟩],
    .empty⟩

theorem checked3225 : row3225.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row3226 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13544639/10000000), (8242007/5000000), (29494839/10000000)⟩],
    .empty⟩

theorem checked3226 : row3226.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row3227 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1677547/1250000), (16053233/10000000), (14558137/5000000)⟩],
    .empty⟩

theorem checked3227 : row3227.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row3228 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6655913/5000000), (15659039/10000000), (14370691/5000000)⟩],
    .empty⟩

theorem checked3228 : row3228.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row3229 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3298817/2500000), (3817383/2500000), (28353817/10000000)⟩],
    .empty⟩

theorem checked3229 : row3229.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row3230 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1627767/1250000), (7422113/5000000), (6979981/2500000)⟩],
    .empty⟩

theorem checked3230 : row3230.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row3231 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12884797/10000000), (7230019/5000000), (3438111/1250000)⟩],
    .empty⟩

theorem checked3231 : row3231.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row3232 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6332547/5000000), (2808097/2000000), (26993551/10000000)⟩],
    .empty⟩

theorem checked3232 : row3232.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row3233 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3055631/2500000), (6823573/5000000), (13006279/5000000)⟩],
    .empty⟩

theorem checked3233 : row3233.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed230 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3220, checked3220⟩
  | ⟨1, _⟩ => ⟨row3221, checked3221⟩
  | ⟨2, _⟩ => ⟨row3222, checked3222⟩
  | ⟨3, _⟩ => ⟨row3223, checked3223⟩
  | ⟨4, _⟩ => ⟨row3224, checked3224⟩
  | ⟨5, _⟩ => ⟨row3225, checked3225⟩
  | ⟨6, _⟩ => ⟨row3226, checked3226⟩
  | ⟨7, _⟩ => ⟨row3227, checked3227⟩
  | ⟨8, _⟩ => ⟨row3228, checked3228⟩
  | ⟨9, _⟩ => ⟨row3229, checked3229⟩
  | ⟨10, _⟩ => ⟨row3230, checked3230⟩
  | ⟨11, _⟩ => ⟨row3231, checked3231⟩
  | ⟨12, _⟩ => ⟨row3232, checked3232⟩
  | ⟨13, _⟩ => ⟨row3233, checked3233⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
