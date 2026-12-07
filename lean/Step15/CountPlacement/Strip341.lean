module

public import Step15.Cover.Strip341

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip341Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(341/840), (57/140)⟩, ⟨(1/4), (1/2)⟩, strip341From0.certified 0 (by decide +kernel)⟩

def strip341Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(341/840), (57/140)⟩, ⟨(-1/2), 0⟩, strip341From0.certified 1 (by decide +kernel)⟩

def strip341Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(341/840), (57/140)⟩, ⟨0, (1/2)⟩, strip341From0.certified 2 (by decide +kernel)⟩

def strip341Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(341/840), (57/140)⟩, ⟨0, (1/2)⟩, strip341From0.certified 3 (by decide +kernel)⟩

def strip341Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(341/840), (57/140)⟩, ⟨(-1/2), 0⟩, strip341From0.certified 4 (by decide +kernel)⟩

def strip341Box0 : CountCover :=
  ⟨⟨⟨(341/840), (57/140)⟩, ⟨(-76393/50000), (41541/100000)⟩, (11211/100000), (46011/50000), (40513/100000), (13663/25000), (11101/100000), (11211/100000), (368481612833/350000000000), ⟨(306922123/625000000), (4988502291/10000000000)⟩, ⟨(-381086655516363/500000000000000), (207227373670431/1000000000000000)⟩⟩,
   [⟨⟨(341/840), (57/140)⟩, [strip341Cell0, strip341Cell1, strip341Cell2]⟩]⟩

theorem strip341Box0_checked : strip341Box0.check 15 = true := by decide +kernel

def strip341Box1 : CountCover :=
  ⟨⟨⟨(341/840), (57/140)⟩, ⟨(2077/5000), (84871/100000)⟩, (2221/50000), (96577/100000), (31391/100000), (44021/100000), (551/12500), (2221/50000), (368481612833/350000000000), ⟨(306922123/625000000), (4943064681/10000000000)⟩, ⟨(637477249471/3125000000000), (419522842541151/1000000000000000)⟩⟩,
   [⟨⟨(341/840), (57/140)⟩, [strip341Cell3, strip341Cell4]⟩]⟩

theorem strip341Box1_checked : strip341Box1.check 15 = true := by decide +kernel

def strip341Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip341Box0, strip341Box0_checked⟩,
   ⟨strip341Box1, strip341Box1_checked⟩]

end Sharp.Step15.CountPlacement
