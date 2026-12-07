module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2898 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1354343/2500000), (134159/78125), (2054911/1250000)⟩],
    .empty⟩

theorem checked2898 : row2898.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row2899 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1075779/2000000), (16935983/10000000), (16666691/10000000)⟩],
    .empty⟩

theorem checked2899 : row2899.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row2900 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1078477/2000000), (2069489/1250000), (8449131/5000000)⟩],
    .empty⟩

theorem checked2900 : row2900.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row2901 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1366597/2500000), (4032583/2500000), (17054591/10000000)⟩],
    .empty⟩

theorem checked2901 : row2901.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row2902 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5559023/10000000), (15729181/10000000), (2150583/1250000)⟩],
    .empty⟩

theorem checked2902 : row2902.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row2903 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5616681/10000000), (3823623/2500000), (17292651/10000000)⟩],
    .empty⟩

theorem checked2903 : row2903.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row2904 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5664971/10000000), (7428079/5000000), (346957/200000)⟩],
    .empty⟩

theorem checked2904 : row2904.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row2905 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5703347/10000000), (7209733/5000000), (17371271/10000000)⟩],
    .empty⟩

theorem checked2905 : row2905.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row2906 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5791751/10000000), (2820441/2000000), (17501077/10000000)⟩],
    .empty⟩

theorem checked2906 : row2906.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row2907 : ProjectionRecord :=
  ⟨.defect,
    [⟨(736799/1250000), (13874651/10000000), (1109047/625000)⟩],
    .empty⟩

theorem checked2907 : row2907.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row2908 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5960967/10000000), (13603107/10000000), (17932079/10000000)⟩],
    .empty⟩

theorem checked2908 : row2908.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row2909 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1510903/2500000), (6677463/5000000), (18115461/10000000)⟩],
    .empty⟩

theorem checked2909 : row2909.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row2910 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1519881/2500000), (13057341/10000000), (9116371/5000000)⟩],
    .empty⟩

theorem checked2910 : row2910.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row2911 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(6038689/10000000), (12787839/10000000), (1129861/625000)⟩],
    .empty⟩

theorem checked2911 : row2911.check Seed.band06.val.rho (Seed.band06.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed207 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2898, checked2898⟩
  | ⟨1, _⟩ => ⟨row2899, checked2899⟩
  | ⟨2, _⟩ => ⟨row2900, checked2900⟩
  | ⟨3, _⟩ => ⟨row2901, checked2901⟩
  | ⟨4, _⟩ => ⟨row2902, checked2902⟩
  | ⟨5, _⟩ => ⟨row2903, checked2903⟩
  | ⟨6, _⟩ => ⟨row2904, checked2904⟩
  | ⟨7, _⟩ => ⟨row2905, checked2905⟩
  | ⟨8, _⟩ => ⟨row2906, checked2906⟩
  | ⟨9, _⟩ => ⟨row2907, checked2907⟩
  | ⟨10, _⟩ => ⟨row2908, checked2908⟩
  | ⟨11, _⟩ => ⟨row2909, checked2909⟩
  | ⟨12, _⟩ => ⟨row2910, checked2910⟩
  | ⟨13, _⟩ => ⟨row2911, checked2911⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
