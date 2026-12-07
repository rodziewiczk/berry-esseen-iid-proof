module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row14 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2039747/5000000), (6146903/5000000), (334913/200000)⟩],
    .empty⟩

theorem checked14 : row14.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row15 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4080303/10000000), (12288409/10000000), (8371909/5000000)⟩],
    .empty⟩

theorem checked15 : row15.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row16 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1020267/2500000), (6141403/5000000), (669671/400000)⟩],
    .empty⟩

theorem checked16 : row16.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row17 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1020447/2500000), (12277001/10000000), (8369761/5000000)⟩],
    .empty⟩

theorem checked17 : row17.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row18 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4082463/10000000), (3067749/2500000), (8368529/5000000)⟩],
    .empty⟩

theorem checked18 : row18.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row19 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4083093/10000000), (6130507/5000000), (1045899/625000)⟩],
    .empty⟩

theorem checked19 : row19.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row20 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2041839/5000000), (6113451/5000000), (8365751/5000000)⟩],
    .empty⟩

theorem checked20 : row20.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row21 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4065717/10000000), (12162449/10000000), (3340211/2000000)⟩],
    .empty⟩

theorem checked21 : row21.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row22 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2032741/5000000), (12128369/10000000), (3338859/2000000)⟩],
    .empty⟩

theorem checked22 : row22.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row23 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1014671/2500000), (2418861/2000000), (832813/500000)⟩],
    .empty⟩

theorem checked23 : row23.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row24 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1012959/2500000), (12060657/10000000), (16617999/10000000)⟩],
    .empty⟩

theorem checked24 : row24.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row25 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4044941/10000000), (12028167/10000000), (16579517/10000000)⟩],
    .empty⟩

theorem checked25 : row25.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row26 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4037999/10000000), (1199569/1000000), (16540817/10000000)⟩],
    .empty⟩

theorem checked26 : row26.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row27 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1007753/2500000), (1495403/1250000), (8250951/5000000)⟩],
    .empty⟩

theorem checked27 : row27.check Seed.band00.val.rho (Seed.band00.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed001 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row14, checked14⟩
  | ⟨1, _⟩ => ⟨row15, checked15⟩
  | ⟨2, _⟩ => ⟨row16, checked16⟩
  | ⟨3, _⟩ => ⟨row17, checked17⟩
  | ⟨4, _⟩ => ⟨row18, checked18⟩
  | ⟨5, _⟩ => ⟨row19, checked19⟩
  | ⟨6, _⟩ => ⟨row20, checked20⟩
  | ⟨7, _⟩ => ⟨row21, checked21⟩
  | ⟨8, _⟩ => ⟨row22, checked22⟩
  | ⟨9, _⟩ => ⟨row23, checked23⟩
  | ⟨10, _⟩ => ⟨row24, checked24⟩
  | ⟨11, _⟩ => ⟨row25, checked25⟩
  | ⟨12, _⟩ => ⟨row26, checked26⟩
  | ⟨13, _⟩ => ⟨row27, checked27⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
