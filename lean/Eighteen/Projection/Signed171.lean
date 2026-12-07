module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2394 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1587629/2500000), (17077629/10000000), (5109623/2500000)⟩],
    .empty⟩

theorem checked2394 : row2394.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row2395 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6399513/10000000), (4194681/2500000), (1279831/625000)⟩],
    .empty⟩

theorem checked2395 : row2395.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row2396 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3220381/5000000), (3279297/2000000), (4097769/2000000)⟩],
    .empty⟩

theorem checked2396 : row2396.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row2397 : ProjectionRecord :=
  ⟨.defect,
    [⟨(64533/100000), (7993929/5000000), (20451753/10000000)⟩],
    .empty⟩

theorem checked2397 : row2397.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row2398 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3239073/5000000), (15602627/10000000), (2551427/1250000)⟩],
    .empty⟩

theorem checked2398 : row2398.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row2399 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6494479/10000000), (3043291/2000000), (20346241/10000000)⟩],
    .empty⟩

theorem checked2399 : row2399.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row2400 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6467137/10000000), (7393837/5000000), (2022023/1000000)⟩],
    .empty⟩

theorem checked2400 : row2400.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row2401 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6466141/10000000), (1800093/1250000), (10054043/5000000)⟩],
    .empty⟩

theorem checked2401 : row2401.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row2402 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3218089/5000000), (2797969/2000000), (19952449/10000000)⟩],
    .empty⟩

theorem checked2402 : row2402.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row2403 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6397747/10000000), (6797589/5000000), (1235973/625000)⟩],
    .empty⟩

theorem checked2403 : row2403.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row2404 : ProjectionRecord :=
  ⟨.defect,
    [⟨(792199/1250000), (13185639/10000000), (4891091/2500000)⟩],
    .empty⟩

theorem checked2404 : row2404.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row2405 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6302281/10000000), (1281571/1000000), (4841899/2500000)⟩],
    .empty⟩

theorem checked2405 : row2405.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row2406 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1559757/2500000), (12424047/10000000), (19131197/10000000)⟩],
    .empty⟩

theorem checked2406 : row2406.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row2407 : ProjectionRecord :=
  ⟨.defect,
    [⟨(151287/250000), (1200507/1000000), (929437/500000)⟩],
    .empty⟩

theorem checked2407 : row2407.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed171 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2394, checked2394⟩
  | ⟨1, _⟩ => ⟨row2395, checked2395⟩
  | ⟨2, _⟩ => ⟨row2396, checked2396⟩
  | ⟨3, _⟩ => ⟨row2397, checked2397⟩
  | ⟨4, _⟩ => ⟨row2398, checked2398⟩
  | ⟨5, _⟩ => ⟨row2399, checked2399⟩
  | ⟨6, _⟩ => ⟨row2400, checked2400⟩
  | ⟨7, _⟩ => ⟨row2401, checked2401⟩
  | ⟨8, _⟩ => ⟨row2402, checked2402⟩
  | ⟨9, _⟩ => ⟨row2403, checked2403⟩
  | ⟨10, _⟩ => ⟨row2404, checked2404⟩
  | ⟨11, _⟩ => ⟨row2405, checked2405⟩
  | ⟨12, _⟩ => ⟨row2406, checked2406⟩
  | ⟨13, _⟩ => ⟨row2407, checked2407⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
