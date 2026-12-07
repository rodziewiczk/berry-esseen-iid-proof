module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2310 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10625137/10000000), (853809/500000), (5680263/2000000)⟩],
    .empty⟩

theorem checked2310 : row2310.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row2311 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5304011/5000000), (210303/125000), (28236941/10000000)⟩],
    .empty⟩

theorem checked2311 : row2311.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row2312 : ProjectionRecord :=
  ⟨.defect,
    [⟨(528447/500000), (16505251/10000000), (28047033/10000000)⟩],
    .empty⟩

theorem checked2312 : row2312.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row2313 : ProjectionRecord :=
  ⟨.defect,
    [⟨(105629/100000), (8113999/5000000), (13939859/5000000)⟩],
    .empty⟩

theorem checked2313 : row2313.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row2314 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10527969/10000000), (7963639/5000000), (13840737/5000000)⟩],
    .empty⟩

theorem checked2314 : row2314.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row2315 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1310911/1250000), (15627533/10000000), (13736351/5000000)⟩],
    .empty⟩

theorem checked2315 : row2315.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row2316 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10463379/10000000), (3838081/2500000), (27272947/10000000)⟩],
    .empty⟩

theorem checked2316 : row2316.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row2317 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10396461/10000000), (15047413/10000000), (27031253/10000000)⟩],
    .empty⟩

theorem checked2317 : row2317.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row2318 : ProjectionRecord :=
  ⟨.defect,
    [⟨(206777/200000), (14762287/10000000), (1339633/500000)⟩],
    .empty⟩

theorem checked2318 : row2318.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row2319 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5131181/5000000), (2892961/2000000), (26533323/10000000)⟩],
    .empty⟩

theorem checked2319 : row2319.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row2320 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10194151/10000000), (14182123/10000000), (6569141/2500000)⟩],
    .empty⟩

theorem checked2320 : row2320.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row2321 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10120833/10000000), (13900829/10000000), (13005579/5000000)⟩],
    .empty⟩

theorem checked2321 : row2321.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row2322 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5008579/5000000), (6804419/5000000), (12847937/5000000)⟩],
    .empty⟩

theorem checked2322 : row2322.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row2323 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4888567/5000000), (1666337/1250000), (12518899/5000000)⟩],
    .empty⟩

theorem checked2323 : row2323.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed165 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2310, checked2310⟩
  | ⟨1, _⟩ => ⟨row2311, checked2311⟩
  | ⟨2, _⟩ => ⟨row2312, checked2312⟩
  | ⟨3, _⟩ => ⟨row2313, checked2313⟩
  | ⟨4, _⟩ => ⟨row2314, checked2314⟩
  | ⟨5, _⟩ => ⟨row2315, checked2315⟩
  | ⟨6, _⟩ => ⟨row2316, checked2316⟩
  | ⟨7, _⟩ => ⟨row2317, checked2317⟩
  | ⟨8, _⟩ => ⟨row2318, checked2318⟩
  | ⟨9, _⟩ => ⟨row2319, checked2319⟩
  | ⟨10, _⟩ => ⟨row2320, checked2320⟩
  | ⟨11, _⟩ => ⟨row2321, checked2321⟩
  | ⟨12, _⟩ => ⟨row2322, checked2322⟩
  | ⟨13, _⟩ => ⟨row2323, checked2323⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
