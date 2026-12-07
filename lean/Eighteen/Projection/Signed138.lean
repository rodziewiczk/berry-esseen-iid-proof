module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1932 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5984897/10000000), (8131901/5000000), (20085809/10000000)⟩],
    .empty⟩

theorem checked1932 : row1932.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row1933 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3009573/5000000), (8008013/5000000), (20106201/10000000)⟩],
    .empty⟩

theorem checked1933 : row1933.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row1934 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3008243/5000000), (7826747/5000000), (20071441/10000000)⟩],
    .empty⟩

theorem checked1934 : row1934.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row1935 : ProjectionRecord :=
  ⟨.defect,
    [⟨(604009/1000000), (7665149/5000000), (10027299/5000000)⟩],
    .empty⟩

theorem checked1935 : row1935.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row1936 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3029073/5000000), (1875813/1250000), (4003937/2000000)⟩],
    .empty⟩

theorem checked1936 : row1936.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row1937 : ProjectionRecord :=
  ⟨.defect,
    [⟨(121411/200000), (14682343/10000000), (19967189/10000000)⟩],
    .empty⟩

theorem checked1937 : row1937.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row1938 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6057861/10000000), (14333457/10000000), (2484511/1250000)⟩],
    .empty⟩

theorem checked1938 : row1938.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row1939 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1514691/2500000), (14009257/10000000), (19790009/10000000)⟩],
    .empty⟩

theorem checked1939 : row1939.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row1940 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6034691/10000000), (6830541/5000000), (19666679/10000000)⟩],
    .empty⟩

theorem checked1940 : row1940.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row1941 : ProjectionRecord :=
  ⟨.defect,
    [⟨(753003/1250000), (534023/400000), (19548897/10000000)⟩],
    .empty⟩

theorem checked1941 : row1941.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row1942 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5977663/10000000), (13003849/10000000), (2422899/1250000)⟩],
    .empty⟩

theorem checked1942 : row1942.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row1943 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1484181/2500000), (633569/500000), (384301/200000)⟩],
    .empty⟩

theorem checked1943 : row1943.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row1944 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5880571/10000000), (12327951/10000000), (118889/62500)⟩],
    .empty⟩

theorem checked1944 : row1944.check Seed.band04.val.rho (Seed.band04.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row1945 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5772593/10000000), (2404149/2000000), (3722589/2000000)⟩],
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

end Sharp.Eighteen.Projection
