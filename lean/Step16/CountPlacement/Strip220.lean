module

public import Step16.Cover.Strip220

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip220Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(11/42), (221/840)⟩, ⟨(-3/4), (-1/2)⟩, strip220From0.certified 0 (by decide +kernel)⟩

def strip220Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(11/42), (221/840)⟩, ⟨(-1/2), (-3/8)⟩, strip220From0.certified 1 (by decide +kernel)⟩

def strip220Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(11/42), (221/840)⟩, ⟨(-3/8), (-5/16)⟩, strip220From0.certified 2 (by decide +kernel)⟩

def strip220Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(11/42), (221/840)⟩, ⟨(-5/16), (-1/4)⟩, strip220From0.certified 3 (by decide +kernel)⟩

def strip220Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(11/42), (221/840)⟩, ⟨(-1/4), 0⟩, strip220From0.certified 4 (by decide +kernel)⟩

def strip220Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(11/42), (21/80)⟩, ⟨(-11/16), (-5/8)⟩, strip220From0.certified 5 (by decide +kernel)⟩

def strip220Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(21/80), (221/840)⟩, ⟨(-11/16), (-5/8)⟩, strip220From0.certified 6 (by decide +kernel)⟩

def strip220Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(11/42), (221/840)⟩, ⟨(-5/8), (-1/2)⟩, strip220From0.certified 7 (by decide +kernel)⟩

def strip220Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(11/42), (221/840)⟩, ⟨(-1/2), (-1/4)⟩, strip220From0.certified 8 (by decide +kernel)⟩

def strip220Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(11/42), (221/840)⟩, ⟨(-1/4), 0⟩, strip220From0.certified 9 (by decide +kernel)⟩

def strip220Box0 : CountCover :=
  ⟨⟨⟨(11/42), (221/840)⟩, ⟨(-87519/50000), (-40411/50000)⟩, (23741/100000), (43493/50000), (57603/100000), (85429/100000), (23741/100000), (6889/50000), (678020167146371710726722399856127019658067365078319/502811801112778421328743925162599703951075000000000), ⟨(1099177697/2500000000), (456852557/1000000000)⟩, ⟨(-39983278936083/50000000000000), (-44418869913467/125000000000000)⟩⟩,
   [⟨⟨(11/42), (221/840)⟩, [strip220Cell0, strip220Cell1, strip220Cell2, strip220Cell3, strip220Cell4]⟩]⟩

theorem strip220Box0_checked : strip220Box0.check 16 = true := by decide +kernel

def strip220Box1 : CountCover :=
  ⟨⟨⟨(11/42), (221/840)⟩, ⟨(16869/50000), (148299/100000)⟩, (28503/100000), (10489/12500), (30897/50000), (22319/25000), (28503/100000), (849/5000), (16555826556602295785550842750060306211872517721511/12354510728640566484584348152860033435534375000000), ⟨(1099177697/2500000000), (2300491843/5000000000)⟩, ⟨(18542028570693/125000000000000), (341160639825057/500000000000000)⟩⟩,
   [⟨⟨(11/42), (21/80)⟩, [strip220Cell5, strip220Cell7, strip220Cell8, strip220Cell9]⟩,
    ⟨⟨(21/80), (221/840)⟩, [strip220Cell6, strip220Cell7, strip220Cell8, strip220Cell9]⟩]⟩

theorem strip220Box1_checked : strip220Box1.check 16 = true := by decide +kernel

def strip220Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip220Box0, strip220Box0_checked⟩,
   ⟨strip220Box1, strip220Box1_checked⟩]

end Sharp.Step16.CountPlacement
