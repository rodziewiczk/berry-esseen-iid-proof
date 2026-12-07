module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row980 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6480889/10000000), (1464659/1000000), (10149617/5000000)⟩],
    .empty⟩

theorem checked980 : row980.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row981 : ProjectionRecord :=
  ⟨.defect,
    [⟨(324553/500000), (454761/312500), (6338/3125)⟩],
    .empty⟩

theorem checked981 : row981.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row982 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3249817/5000000), (179763/125000), (162071/80000)⟩],
    .empty⟩

theorem checked982 : row982.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row983 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6506593/10000000), (1420989/1000000), (5057783/2500000)⟩],
    .empty⟩

theorem checked983 : row983.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row984 : ProjectionRecord :=
  ⟨.defect,
    [⟨(324039/500000), (1750087/1250000), (201649/100000)⟩],
    .empty⟩

theorem checked984 : row984.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row985 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6484471/10000000), (2765999/2000000), (2515933/1250000)⟩],
    .empty⟩

theorem checked985 : row985.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row986 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6486513/10000000), (2731911/2000000), (20085229/10000000)⟩],
    .empty⟩

theorem checked986 : row986.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row987 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6486901/10000000), (13489411/10000000), (20038271/10000000)⟩],
    .empty⟩

theorem checked987 : row987.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row988 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3231839/5000000), (13292639/10000000), (9981637/5000000)⟩],
    .empty⟩

theorem checked988 : row988.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row989 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3230373/5000000), (1312507/1000000), (9953579/5000000)⟩],
    .empty⟩

theorem checked989 : row989.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row990 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6456153/10000000), (12963021/10000000), (19846539/10000000)⟩],
    .empty⟩

theorem checked990 : row990.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row991 : ProjectionRecord :=
  ⟨.defect,
    [⟨(802531/1250000), (102131/80000), (61719/31250)⟩],
    .empty⟩

theorem checked991 : row991.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row992 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1282469/2000000), (2521003/2000000), (19680749/10000000)⟩],
    .empty⟩

theorem checked992 : row992.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row993 : ProjectionRecord :=
  ⟨.defect,
    [⟨(793251/1250000), (3111009/2500000), (9714403/5000000)⟩],
    .empty⟩

theorem checked993 : row993.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed070 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row980, checked980⟩
  | ⟨1, _⟩ => ⟨row981, checked981⟩
  | ⟨2, _⟩ => ⟨row982, checked982⟩
  | ⟨3, _⟩ => ⟨row983, checked983⟩
  | ⟨4, _⟩ => ⟨row984, checked984⟩
  | ⟨5, _⟩ => ⟨row985, checked985⟩
  | ⟨6, _⟩ => ⟨row986, checked986⟩
  | ⟨7, _⟩ => ⟨row987, checked987⟩
  | ⟨8, _⟩ => ⟨row988, checked988⟩
  | ⟨9, _⟩ => ⟨row989, checked989⟩
  | ⟨10, _⟩ => ⟨row990, checked990⟩
  | ⟨11, _⟩ => ⟨row991, checked991⟩
  | ⟨12, _⟩ => ⟨row992, checked992⟩
  | ⟨13, _⟩ => ⟨row993, checked993⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
