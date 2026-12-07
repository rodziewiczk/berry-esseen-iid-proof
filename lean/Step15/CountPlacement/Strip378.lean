module

public import Step15.Cover.Strip378

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip378Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(9/20), (379/840)⟩, ⟨0, (1/2)⟩, strip378From0.certified 0 (by decide +kernel)⟩

def strip378Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(9/20), (379/840)⟩, ⟨(-1/2), 0⟩, strip378From0.certified 1 (by decide +kernel)⟩

def strip378Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(9/20), (379/840)⟩, ⟨(-1/2), 0⟩, strip378From0.certified 2 (by decide +kernel)⟩

def strip378Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(9/20), (379/840)⟩, ⟨0, (1/2)⟩, strip378From0.certified 3 (by decide +kernel)⟩

def strip378Box0 : CountCover :=
  ⟨⟨⟨(9/20), (379/840)⟩, ⟨(-17363/20000), (21347/50000)⟩, (1747/50000), (97357/100000), (7839/25000), (7287/20000), (797/25000), (1747/50000), (4260371963639/4200000000000), ⟨(994987437/2000000000), (499946961/1000000000)⟩, ⟨(-8680579083843/20000000000000), (10672367776467/50000000000000)⟩⟩,
   [⟨⟨(9/20), (379/840)⟩, [strip378Cell0, strip378Cell1]⟩]⟩

theorem strip378Box0_checked : strip378Box0.check 15 = true := by decide +kernel

def strip378Box1 : CountCover :=
  ⟨⟨⟨(9/20), (379/840)⟩, ⟨(42693/100000), (16631/25000)⟩, (1579/100000), (98777/100000), (597/2000), (4277/12500), (729/50000), (1579/100000), (4260371963639/4200000000000), ⟨(994987437/2000000000), (4986685243/10000000000)⟩, ⟨(42478998647841/200000000000000), (82933562276333/250000000000000)⟩⟩,
   [⟨⟨(9/20), (379/840)⟩, [strip378Cell2, strip378Cell3]⟩]⟩

theorem strip378Box1_checked : strip378Box1.check 15 = true := by decide +kernel

def strip378Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip378Box0, strip378Box0_checked⟩,
   ⟨strip378Box1, strip378Box1_checked⟩]

end Sharp.Step15.CountPlacement
