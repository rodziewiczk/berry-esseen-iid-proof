module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1932 : ProjectionRecord :=
  ⟨.defect,
    [⟨(236709/312500), (16665519/10000000), (10229261/5000000)⟩],
    .empty⟩

theorem checked1932 : row1932.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row1933 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1904013/2500000), (4104069/2500000), (10237679/5000000)⟩],
    .empty⟩

theorem checked1933 : row1933.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row1934 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7605137/10000000), (16045881/10000000), (10215379/5000000)⟩],
    .empty⟩

theorem checked1934 : row1934.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row1935 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3816843/5000000), (7860883/5000000), (20410759/10000000)⟩],
    .empty⟩

theorem checked1935 : row1935.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row1936 : ProjectionRecord :=
  ⟨.defect,
    [⟨(153111/200000), (7698529/5000000), (1018643/500000)⟩],
    .empty⟩

theorem checked1936 : row1936.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row1937 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3835299/5000000), (7535991/5000000), (1015877/500000)⟩],
    .empty⟩

theorem checked1937 : row1937.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row1938 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7650109/10000000), (7358717/5000000), (20219449/10000000)⟩],
    .empty⟩

theorem checked1938 : row1938.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row1939 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3825639/5000000), (7196153/5000000), (2516361/1250000)⟩],
    .empty⟩

theorem checked1939 : row1939.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row1940 : ProjectionRecord :=
  ⟨.defect,
    [⟨(476069/625000), (7019189/5000000), (20000987/10000000)⟩],
    .empty⟩

theorem checked1940 : row1940.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row1941 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1520859/2000000), (6857049/5000000), (4970261/2500000)⟩],
    .empty⟩

theorem checked1941 : row1941.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row1942 : ProjectionRecord :=
  ⟨.defect,
    [⟨(942593/1250000), (6678873/5000000), (19707137/10000000)⟩,
     ⟨(4886491/10000000), (1007811/1250000), (5786561/5000000)⟩],
    .empty⟩

theorem checked1942 : row1942.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row1943 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3743151/5000000), (13019767/10000000), (19533021/10000000)⟩,
     ⟨(1213097/2500000), (7860557/10000000), (11455521/10000000)⟩],
    .empty⟩

theorem checked1943 : row1943.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row1944 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1482193/2000000), (158357/125000), (9666171/5000000)⟩],
    .empty⟩

theorem checked1944 : row1944.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row1945 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7280581/10000000), (2472043/2000000), (18923287/10000000)⟩],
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

end Sharp.Step15.Projection
