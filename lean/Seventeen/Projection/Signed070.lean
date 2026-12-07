module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row980 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6008943/10000000), (14532607/10000000), (20195809/10000000)⟩],
    .empty⟩

theorem checked980 : row980.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row981 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6018483/10000000), (7219341/5000000), (20178647/10000000)⟩],
    .empty⟩

theorem checked981 : row981.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row982 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3013261/5000000), (14267589/10000000), (1007819/500000)⟩],
    .empty⟩

theorem checked982 : row982.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row983 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6033043/10000000), (14096659/10000000), (20129083/10000000)⟩],
    .empty⟩

theorem checked983 : row983.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row984 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6010843/10000000), (13890131/10000000), (1254093/625000)⟩],
    .empty⟩

theorem checked984 : row984.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row985 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3007147/5000000), (13719653/10000000), (4005693/2000000)⟩],
    .empty⟩

theorem checked985 : row985.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row986 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1504049/2500000), (13549441/10000000), (2498329/1250000)⟩],
    .empty⟩

theorem checked986 : row986.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row987 : ProjectionRecord :=
  ⟨.defect,
    [⟨(188017/312500), (6689763/5000000), (9970031/5000000)⟩],
    .empty⟩

theorem checked987 : row987.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row988 : ProjectionRecord :=
  ⟨.defect,
    [⟨(374751/625000), (13184511/10000000), (1986681/1000000)⟩],
    .empty⟩

theorem checked988 : row988.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row989 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1198649/2000000), (13021711/10000000), (19811057/10000000)⟩],
    .empty⟩

theorem checked989 : row989.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row990 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1197783/2000000), (12859897/10000000), (4937697/2500000)⟩],
    .empty⟩

theorem checked990 : row990.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row991 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5957189/10000000), (63329/50000), (19656799/10000000)⟩],
    .empty⟩

theorem checked991 : row991.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row992 : ProjectionRecord :=
  ⟨.defect,
    [⟨(23799/40000), (12504681/10000000), (19587791/10000000)⟩],
    .empty⟩

theorem checked992 : row992.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row993 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5887433/10000000), (3085987/2500000), (1208487/625000)⟩],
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

end Sharp.Seventeen.Projection
