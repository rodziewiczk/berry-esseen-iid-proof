module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row980 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2801687/5000000), (3608993/2500000), (20105383/10000000)⟩],
    .empty⟩

theorem checked980 : row980.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row981 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1402783/2500000), (3586171/2500000), (20084053/10000000)⟩],
    .empty⟩

theorem checked981 : row981.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row982 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1404351/2500000), (885857/625000), (10028711/5000000)⟩],
    .empty⟩

theorem checked982 : row982.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row983 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5622177/10000000), (7001451/5000000), (20025569/10000000)⟩],
    .empty⟩

theorem checked983 : row983.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row984 : ProjectionRecord :=
  ⟨.defect,
    [⟨(87523/156250), (13798623/10000000), (2494891/1250000)⟩],
    .empty⟩

theorem checked984 : row984.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row985 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5603219/10000000), (13628259/10000000), (1244823/625000)⟩],
    .empty⟩

theorem checked985 : row985.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row986 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5603443/10000000), (6729079/5000000), (19870219/10000000)⟩],
    .empty⟩

theorem checked986 : row986.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row987 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5602141/10000000), (6644177/5000000), (19818361/10000000)⟩],
    .empty⟩

theorem checked987 : row987.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row988 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2791063/5000000), (13097843/10000000), (19740781/10000000)⟩],
    .empty⟩

theorem checked988 : row988.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row989 : ProjectionRecord :=
  ⟨.defect,
    [⟨(557777/1000000), (6467923/5000000), (9839699/5000000)⟩],
    .empty⟩

theorem checked989 : row989.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row990 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5571891/10000000), (2554827/2000000), (980667/500000)⟩],
    .empty⟩

theorem checked990 : row990.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row991 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5541753/10000000), (2516429/2000000), (19515197/10000000)⟩],
    .empty⟩

theorem checked991 : row991.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row992 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1383211/2500000), (6210563/5000000), (4860021/2500000)⟩],
    .empty⟩

theorem checked992 : row992.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row993 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5455273/10000000), (12237759/10000000), (4790003/2500000)⟩],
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

end Sharp.Eighteen.Projection
