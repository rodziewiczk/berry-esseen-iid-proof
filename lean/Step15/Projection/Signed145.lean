module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2030 : ProjectionRecord :=
  ⟨.defect,
    [⟨(685249/1250000), (4096447/2500000), (13478921/10000000)⟩],
    .empty⟩

theorem checked2030 : row2030.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row2031 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5497533/10000000), (8138683/5000000), (13709677/10000000)⟩],
    .empty⟩

theorem checked2031 : row2031.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row2032 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2707901/5000000), (15959497/10000000), (13872881/10000000)⟩],
    .empty⟩

theorem checked2032 : row2032.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row2033 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5360759/10000000), (3133527/2000000), (14048749/10000000)⟩],
    .empty⟩

theorem checked2033 : row2033.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row2034 : ProjectionRecord :=
  ⟨.defect,
    [⟨(527653/1000000), (15345293/10000000), (7087641/5000000)⟩],
    .empty⟩

theorem checked2034 : row2034.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row2035 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5258291/10000000), (7559811/5000000), (14377043/10000000)⟩],
    .empty⟩

theorem checked2035 : row2035.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row2036 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5233013/10000000), (14977613/10000000), (7325799/5000000)⟩],
    .empty⟩

theorem checked2036 : row2036.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row2037 : ProjectionRecord :=
  ⟨.defect,
    [⟨(521567/1000000), (3706451/2500000), (7455301/5000000)⟩,
     ⟨(99707/312500), (781689/1000000), (1082479/1250000)⟩],
    .empty⟩

theorem checked2037 : row2037.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row2038 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5304329/10000000), (7332223/5000000), (15153639/10000000)⟩,
     ⟨(3253433/10000000), (7687003/10000000), (8826609/10000000)⟩],
    .empty⟩

theorem checked2038 : row2038.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row2039 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5389383/10000000), (2898761/2000000), (7690171/5000000)⟩,
     ⟨(823803/2500000), (1888547/2500000), (8895243/10000000)⟩],
    .empty⟩

theorem checked2039 : row2039.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row2040 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5470397/10000000), (14314169/10000000), (1559039/1000000)⟩,
     ⟨(1663937/5000000), (7418693/10000000), (1784903/2000000)⟩],
    .empty⟩

theorem checked2040 : row2040.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row2041 : ProjectionRecord :=
  ⟨.defect,
    [⟨(173343/312500), (14125841/10000000), (15783503/10000000)⟩,
     ⟨(1678901/5000000), (291231/400000), (2235803/2500000)⟩],
    .empty⟩

theorem checked2041 : row2041.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row2042 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2809381/5000000), (13929147/10000000), (15959443/10000000)⟩,
     ⟨(1692443/5000000), (1428141/2000000), (71609/80000)⟩],
    .empty⟩

theorem checked2042 : row2042.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row2043 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2824689/5000000), (6862217/5000000), (4002047/2500000)⟩,
     ⟨(1688813/5000000), (3496937/5000000), (8815257/10000000)⟩],
    .empty⟩

theorem checked2043 : row2043.check Seed.band04.val.rho (Seed.band04.val.signs[17]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed145 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[17]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2030, checked2030⟩
  | ⟨1, _⟩ => ⟨row2031, checked2031⟩
  | ⟨2, _⟩ => ⟨row2032, checked2032⟩
  | ⟨3, _⟩ => ⟨row2033, checked2033⟩
  | ⟨4, _⟩ => ⟨row2034, checked2034⟩
  | ⟨5, _⟩ => ⟨row2035, checked2035⟩
  | ⟨6, _⟩ => ⟨row2036, checked2036⟩
  | ⟨7, _⟩ => ⟨row2037, checked2037⟩
  | ⟨8, _⟩ => ⟨row2038, checked2038⟩
  | ⟨9, _⟩ => ⟨row2039, checked2039⟩
  | ⟨10, _⟩ => ⟨row2040, checked2040⟩
  | ⟨11, _⟩ => ⟨row2041, checked2041⟩
  | ⟨12, _⟩ => ⟨row2042, checked2042⟩
  | ⟨13, _⟩ => ⟨row2043, checked2043⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
