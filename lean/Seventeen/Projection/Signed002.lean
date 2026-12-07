module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row28 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4185531/10000000), (12396681/10000000), (16318959/10000000)⟩],
    .empty⟩

theorem checked28 : row28.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row29 : ProjectionRecord :=
  ⟨.defect,
    [⟨(837321/2000000), (6194739/5000000), (8158791/5000000)⟩],
    .empty⟩

theorem checked29 : row29.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row30 : ProjectionRecord :=
  ⟨.defect,
    [⟨(418761/1000000), (12381981/10000000), (8157941/5000000)⟩],
    .empty⟩

theorem checked30 : row30.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row31 : ProjectionRecord :=
  ⟨.defect,
    [⟨(837709/2000000), (12374193/10000000), (16313859/10000000)⟩],
    .empty⟩

theorem checked31 : row31.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row32 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4189409/10000000), (12347609/10000000), (3262303/2000000)⟩],
    .empty⟩

theorem checked32 : row32.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row33 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2095101/5000000), (1230511/1000000), (326177/200000)⟩],
    .empty⟩

theorem checked33 : row33.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row34 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1047731/2500000), (6131317/5000000), (3261173/2000000)⟩],
    .empty⟩

theorem checked34 : row34.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row35 : ProjectionRecord :=
  ⟨.defect,
    [⟨(167663/400000), (12220181/10000000), (16302561/10000000)⟩],
    .empty⟩

theorem checked35 : row35.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row36 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2096077/5000000), (1522219/1250000), (814947/500000)⟩],
    .empty⟩

theorem checked36 : row36.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row37 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4192661/10000000), (3033837/2500000), (8147501/5000000)⟩],
    .empty⟩

theorem checked37 : row37.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row38 : ProjectionRecord :=
  ⟨.defect,
    [⟨(833439/2000000), (1507517/1250000), (4059781/2500000)⟩],
    .empty⟩

theorem checked38 : row38.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row39 : ProjectionRecord :=
  ⟨.defect,
    [⟨(831637/2000000), (12017781/10000000), (16191751/10000000)⟩],
    .empty⟩

theorem checked39 : row39.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row40 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1037277/2500000), (11975451/10000000), (16144069/10000000)⟩],
    .empty⟩

theorem checked40 : row40.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row41 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1034991/2500000), (11934451/10000000), (3219217/2000000)⟩],
    .empty⟩

theorem checked41 : row41.check Seed.band00.val.rho (Seed.band00.val.signs[2]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed002 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[2]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row28, checked28⟩
  | ⟨1, _⟩ => ⟨row29, checked29⟩
  | ⟨2, _⟩ => ⟨row30, checked30⟩
  | ⟨3, _⟩ => ⟨row31, checked31⟩
  | ⟨4, _⟩ => ⟨row32, checked32⟩
  | ⟨5, _⟩ => ⟨row33, checked33⟩
  | ⟨6, _⟩ => ⟨row34, checked34⟩
  | ⟨7, _⟩ => ⟨row35, checked35⟩
  | ⟨8, _⟩ => ⟨row36, checked36⟩
  | ⟨9, _⟩ => ⟨row37, checked37⟩
  | ⟨10, _⟩ => ⟨row38, checked38⟩
  | ⟨11, _⟩ => ⟨row39, checked39⟩
  | ⟨12, _⟩ => ⟨row40, checked40⟩
  | ⟨13, _⟩ => ⟨row41, checked41⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
