module

public import Seventeen.Cover.Strip296

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip296Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(37/105), (99/280)⟩, ⟨0, (1/4)⟩, strip296From0.certified 0 (by decide +kernel)⟩

def strip296Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(37/105), (99/280)⟩, ⟨(1/4), (1/2)⟩, strip296From0.certified 1 (by decide +kernel)⟩

def strip296Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(37/105), (99/280)⟩, ⟨(-1/2), 0⟩, strip296From0.certified 2 (by decide +kernel)⟩

def strip296Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(37/105), (99/280)⟩, ⟨0, (1/4)⟩, strip296From0.certified 3 (by decide +kernel)⟩

def strip296Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(37/105), (99/280)⟩, ⟨(1/4), (1/2)⟩, strip296From0.certified 4 (by decide +kernel)⟩

def strip296Cell5 : CountRectangle :=
  ⟨5, 7, ⟨(37/105), (99/280)⟩, ⟨(-1/2), 0⟩, strip296From0.certified 5 (by decide +kernel)⟩

def strip296Box0 : CountCover :=
  ⟨⟨⟨(37/105), (99/280)⟩, ⟨(-39323/25000), (117977/100000)⟩, (13267/100000), (4599/5000), (7693/20000), (58207/100000), (13267/100000), (1387/12500), (198721638779/175000000000), ⟨(4777118553/10000000000), (607714457/1250000000)⟩, ⟨(-23897155592611/31250000000000), (71696328493489/125000000000000)⟩⟩,
   [⟨⟨(37/105), (99/280)⟩, [strip296Cell0, strip296Cell1, strip296Cell2, strip296Cell3, strip296Cell4, strip296Cell5]⟩]⟩

theorem strip296Box0_checked : strip296Box0.check 17 = true := by decide +kernel

def strip296Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip296Box0, strip296Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
