module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1932 : ProjectionRecord :=
  ⟨.defect,
    [⟨(434617/625000), (8253021/5000000), (406209/200000)⟩],
    .empty⟩

theorem checked1932 : row1932.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row1933 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1748139/2500000), (16257379/10000000), (1270543/625000)⟩],
    .empty⟩

theorem checked1933 : row1933.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row1934 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6985113/10000000), (15889953/10000000), (4057571/2000000)⟩],
    .empty⟩

theorem checked1934 : row1934.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row1935 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7011797/10000000), (15566201/10000000), (202691/100000)⟩],
    .empty⟩

theorem checked1935 : row1935.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row1936 : ProjectionRecord :=
  ⟨.defect,
    [⟨(219757/312500), (3810463/2500000), (20232377/10000000)⟩],
    .empty⟩

theorem checked1936 : row1936.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row1937 : ProjectionRecord :=
  ⟨.defect,
    [⟨(55049/78125), (2983427/2000000), (20178169/10000000)⟩],
    .empty⟩

theorem checked1937 : row1937.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row1938 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7029007/10000000), (14564773/10000000), (50207/25000)⟩],
    .empty⟩

theorem checked1938 : row1938.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row1939 : ProjectionRecord :=
  ⟨.defect,
    [⟨(878759/1250000), (14240007/10000000), (9997607/5000000)⟩],
    .empty⟩

theorem checked1939 : row1939.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row1940 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3499993/5000000), (3472063/2500000), (1986787/1000000)⟩],
    .empty⟩

theorem checked1940 : row1940.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row1941 : ProjectionRecord :=
  ⟨.defect,
    [⟨(349399/500000), (54273/40000), (789951/400000)⟩],
    .empty⟩

theorem checked1941 : row1941.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row1942 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3465631/5000000), (13216743/10000000), (19577993/10000000)⟩],
    .empty⟩

theorem checked1942 : row1942.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row1943 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1376437/2000000), (1288089/1000000), (19406199/10000000)⟩],
    .empty⟩

theorem checked1943 : row1943.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row1944 : ProjectionRecord :=
  ⟨.defect,
    [⟨(212951/312500), (12532617/10000000), (19208517/10000000)⟩],
    .empty⟩

theorem checked1944 : row1944.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row1945 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3346243/5000000), (12224711/10000000), (3759871/2000000)⟩],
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

end Sharp.Step16.Projection
