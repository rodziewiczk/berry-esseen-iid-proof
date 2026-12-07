module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1932 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6431079/10000000), (16373981/10000000), (20187947/10000000)⟩],
    .empty⟩

theorem checked1932 : row1932.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row1933 : ProjectionRecord :=
  ⟨.defect,
    [⟨(646741/1000000), (16125799/10000000), (5051839/2500000)⟩],
    .empty⟩

theorem checked1933 : row1933.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row1934 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1615663/2500000), (15760973/10000000), (5042443/2500000)⟩],
    .empty⟩

theorem checked1934 : row1934.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row1935 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6487701/10000000), (15437523/10000000), (2519007/1250000)⟩],
    .empty⟩

theorem checked1935 : row1935.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row1936 : ProjectionRecord :=
  ⟨.defect,
    [⟨(650687/1000000), (7556737/5000000), (5029079/2500000)⟩],
    .empty⟩

theorem checked1936 : row1936.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row1937 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1630011/2500000), (14789057/10000000), (20063037/10000000)⟩],
    .empty⟩

theorem checked1937 : row1937.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row1938 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6505323/10000000), (2887713/2000000), (19969973/10000000)⟩],
    .empty⟩

theorem checked1938 : row1938.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row1939 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6506301/10000000), (1764263/1250000), (3976641/2000000)⟩],
    .empty⟩

theorem checked1939 : row1939.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row1940 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6479519/10000000), (13764209/10000000), (19758027/10000000)⟩],
    .empty⟩

theorem checked1940 : row1940.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row1941 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6468223/10000000), (537977/400000), (19639643/10000000)⟩],
    .empty⟩

theorem checked1941 : row1941.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row1942 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1283429/2000000), (1637557/1250000), (4867893/2500000)⟩],
    .empty⟩

theorem checked1942 : row1942.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row1943 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3186249/5000000), (12766423/10000000), (19301749/10000000)⟩],
    .empty⟩

theorem checked1943 : row1943.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row1944 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3155523/5000000), (3105181/2500000), (4776667/2500000)⟩],
    .empty⟩

theorem checked1944 : row1944.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row1945 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1549127/2500000), (1514149/1250000), (18697427/10000000)⟩],
    .empty⟩

theorem checked1945 : row1945.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed138 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1932, checked1932⟩
  | ⟨1, _⟩ => ⟨row1933, checked1933⟩
  | ⟨2, _⟩ => ⟨row1934, checked1934⟩
  | ⟨3, _⟩ => ⟨row1935, checked1935⟩
  | ⟨4, _⟩ => ⟨row1936, checked1936⟩
  | ⟨5, _⟩ => ⟨row1937, checked1937⟩
  | ⟨6, _⟩ => ⟨row1938, checked1938⟩
  | ⟨7, _⟩ => ⟨row1939, checked1939⟩
  | ⟨8, _⟩ => ⟨row1940, checked1940⟩
  | ⟨9, _⟩ => ⟨row1941, checked1941⟩
  | ⟨10, _⟩ => ⟨row1942, checked1942⟩
  | ⟨11, _⟩ => ⟨row1943, checked1943⟩
  | ⟨12, _⟩ => ⟨row1944, checked1944⟩
  | ⟨13, _⟩ => ⟨row1945, checked1945⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
