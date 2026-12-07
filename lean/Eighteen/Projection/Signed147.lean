module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2058 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4862863/10000000), (16679579/10000000), (12404339/10000000)⟩],
    .empty⟩

theorem checked2058 : row2058.check Seed.band04.val.rho (Seed.band04.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row2059 : ProjectionRecord :=
  ⟨.defect,
    [⟨(970859/2000000), (8292247/5000000), (3146383/2500000)⟩],
    .empty⟩

theorem checked2059 : row2059.check Seed.band04.val.rho (Seed.band04.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row2060 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1211597/2500000), (8204583/5000000), (803/625)⟩],
    .empty⟩

theorem checked2060 : row2060.check Seed.band04.val.rho (Seed.band04.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row2061 : ProjectionRecord :=
  ⟨.defect,
    [⟨(486263/1000000), (1634437/1000000), (6594427/5000000)⟩],
    .empty⟩

theorem checked2061 : row2061.check Seed.band04.val.rho (Seed.band04.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row2062 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4846091/10000000), (2029251/1250000), (2698183/2000000)⟩],
    .empty⟩

theorem checked2062 : row2062.check Seed.band04.val.rho (Seed.band04.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row2063 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2423031/5000000), (8068107/5000000), (1725807/1250000)⟩],
    .empty⟩

theorem checked2063 : row2063.check Seed.band04.val.rho (Seed.band04.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row2064 : ProjectionRecord :=
  ⟨.defect,
    [⟨(301521/625000), (8002933/5000000), (14084431/10000000)⟩,
     ⟨(3063571/10000000), (2182191/2500000), (8709091/10000000)⟩],
    .empty⟩

theorem checked2064 : row2064.check Seed.band04.val.rho (Seed.band04.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row2065 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1204911/2500000), (15888737/10000000), (2874547/2000000)⟩,
     ⟨(3098887/10000000), (8592581/10000000), (8860293/10000000)⟩],
    .empty⟩

theorem checked2065 : row2065.check Seed.band04.val.rho (Seed.band04.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row2066 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4793451/10000000), (7869593/5000000), (7311381/5000000)⟩,
     ⟨(196517/625000), (2112809/2500000), (1798637/2000000)⟩],
    .empty⟩

theorem checked2066 : row2066.check Seed.band04.val.rho (Seed.band04.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row2067 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1191331/2500000), (3895081/2500000), (14858259/10000000)⟩,
     ⟨(796059/2500000), (830717/1000000), (568127/625000)⟩],
    .empty⟩

theorem checked2067 : row2067.check Seed.band04.val.rho (Seed.band04.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row2068 : ProjectionRecord :=
  ⟨.defect,
    [⟨(297947/625000), (772509/500000), (15117/10000)⟩,
     ⟨(3207443/10000000), (4082249/5000000), (454639/500000)⟩],
    .empty⟩

theorem checked2068 : row2068.check Seed.band04.val.rho (Seed.band04.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row2069 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4737297/10000000), (763677/500000), (15322071/10000000)⟩,
     ⟨(3226891/10000000), (8016943/10000000), (4539447/5000000)⟩],
    .empty⟩

theorem checked2069 : row2069.check Seed.band04.val.rho (Seed.band04.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row2070 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4796547/10000000), (15088337/10000000), (7755809/5000000)⟩,
     ⟨(3247827/10000000), (492559/625000), (9079251/10000000)⟩],
    .empty⟩

theorem checked2070 : row2070.check Seed.band04.val.rho (Seed.band04.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row2071 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4831113/10000000), (3723713/2500000), (15601481/10000000)⟩,
     ⟨(3243181/10000000), (241861/312500), (894233/1000000)⟩],
    .empty⟩

theorem checked2071 : row2071.check Seed.band04.val.rho (Seed.band04.val.signs[19]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed147 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[19]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2058, checked2058⟩
  | ⟨1, _⟩ => ⟨row2059, checked2059⟩
  | ⟨2, _⟩ => ⟨row2060, checked2060⟩
  | ⟨3, _⟩ => ⟨row2061, checked2061⟩
  | ⟨4, _⟩ => ⟨row2062, checked2062⟩
  | ⟨5, _⟩ => ⟨row2063, checked2063⟩
  | ⟨6, _⟩ => ⟨row2064, checked2064⟩
  | ⟨7, _⟩ => ⟨row2065, checked2065⟩
  | ⟨8, _⟩ => ⟨row2066, checked2066⟩
  | ⟨9, _⟩ => ⟨row2067, checked2067⟩
  | ⟨10, _⟩ => ⟨row2068, checked2068⟩
  | ⟨11, _⟩ => ⟨row2069, checked2069⟩
  | ⟨12, _⟩ => ⟨row2070, checked2070⟩
  | ⟨13, _⟩ => ⟨row2071, checked2071⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
