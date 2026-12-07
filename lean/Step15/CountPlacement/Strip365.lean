module

public import Step15.Cover.Strip365

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip365Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(73/168), (61/140)⟩, ⟨0, (1/2)⟩, strip365From0.certified 0 (by decide +kernel)⟩

def strip365Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(73/168), (61/140)⟩, ⟨(-1/2), 0⟩, strip365From0.certified 1 (by decide +kernel)⟩

def strip365Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(73/168), (61/140)⟩, ⟨(-1/2), 0⟩, strip365From0.certified 2 (by decide +kernel)⟩

def strip365Box0 : CountCover :=
  ⟨⟨⟨(73/168), (61/140)⟩, ⟨(-99031/100000), (10427/25000)⟩, (1229/25000), (24079/25000), (32209/100000), (20217/50000), (2289/50000), (1229/25000), (205007634357/200000000000), ⟨(77452239/156250000), (199657579/400000000)⟩, ⟨(-19772289705949/40000000000000), (2081829576233/10000000000000)⟩⟩,
   [⟨⟨(73/168), (61/140)⟩, [strip365Cell0, strip365Cell1]⟩]⟩

theorem strip365Box0_checked : strip365Box0.check 15 = true := by decide +kernel

def strip365Box1 : CountCover :=
  ⟨⟨⟨(73/168), (61/140)⟩, ⟨(41707/100000), (18277/25000)⟩, (333/12500), (2449/2500), (30291/100000), (303/800), (78/3125), (333/12500), (205007634357/200000000000), ⟨(77452239/156250000), (1244094417/2500000000)⟩, ⟨(3230300531973/15625000000000), (22738313659509/62500000000000)⟩⟩,
   [⟨⟨(73/168), (61/140)⟩, [strip365Cell2]⟩]⟩

theorem strip365Box1_checked : strip365Box1.check 15 = true := by decide +kernel

def strip365Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip365Box0, strip365Box0_checked⟩,
   ⟨strip365Box1, strip365Box1_checked⟩]

end Sharp.Step15.CountPlacement
