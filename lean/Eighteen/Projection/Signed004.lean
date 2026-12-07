module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row56 : ProjectionRecord :=
  ⟨.defect,
    [⟨(221729/625000), (3078169/2500000), (7612811/5000000)⟩],
    .empty⟩

theorem checked56 : row56.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row57 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3549379/10000000), (1230397/1000000), (15228249/10000000)⟩],
    .empty⟩

theorem checked57 : row57.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row58 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3550991/10000000), (12294767/10000000), (15230309/10000000)⟩],
    .empty⟩

theorem checked58 : row58.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row59 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3552499/10000000), (3060433/2500000), (3046361/2000000)⟩],
    .empty⟩

theorem checked59 : row59.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row60 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3553901/10000000), (6092467/5000000), (7616369/5000000)⟩],
    .empty⟩

theorem checked60 : row60.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row61 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1777599/5000000), (12128159/10000000), (1523311/1000000)⟩],
    .empty⟩

theorem checked61 : row61.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row62 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3556387/10000000), (754463/625000), (15232923/10000000)⟩],
    .empty⟩

theorem checked62 : row62.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row63 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3557469/10000000), (3003671/2500000), (761609/500000)⟩],
    .empty⟩

theorem checked63 : row63.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row64 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3558443/10000000), (2989497/2500000), (15230881/10000000)⟩],
    .empty⟩

theorem checked64 : row64.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row65 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3559307/10000000), (5950661/5000000), (15229029/10000000)⟩],
    .empty⟩

theorem checked65 : row65.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row66 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1780031/5000000), (5922343/5000000), (15226627/10000000)⟩],
    .empty⟩

theorem checked66 : row66.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row67 : ProjectionRecord :=
  ⟨.defect,
    [⟨(711907/2000000), (5894041/5000000), (7608879/5000000)⟩],
    .empty⟩

theorem checked67 : row67.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row68 : ProjectionRecord :=
  ⟨.defect,
    [⟨(177447/500000), (5866023/5000000), (7579021/5000000)⟩],
    .empty⟩

theorem checked68 : row68.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row69 : ProjectionRecord :=
  ⟨.defect,
    [⟨(707649/2000000), (11678081/10000000), (15097821/10000000)⟩],
    .empty⟩

theorem checked69 : row69.check Seed.band00.val.rho (Seed.band00.val.signs[4]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed004 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[4]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row56, checked56⟩
  | ⟨1, _⟩ => ⟨row57, checked57⟩
  | ⟨2, _⟩ => ⟨row58, checked58⟩
  | ⟨3, _⟩ => ⟨row59, checked59⟩
  | ⟨4, _⟩ => ⟨row60, checked60⟩
  | ⟨5, _⟩ => ⟨row61, checked61⟩
  | ⟨6, _⟩ => ⟨row62, checked62⟩
  | ⟨7, _⟩ => ⟨row63, checked63⟩
  | ⟨8, _⟩ => ⟨row64, checked64⟩
  | ⟨9, _⟩ => ⟨row65, checked65⟩
  | ⟨10, _⟩ => ⟨row66, checked66⟩
  | ⟨11, _⟩ => ⟨row67, checked67⟩
  | ⟨12, _⟩ => ⟨row68, checked68⟩
  | ⟨13, _⟩ => ⟨row69, checked69⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
