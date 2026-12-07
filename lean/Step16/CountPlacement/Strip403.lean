module

public import Step16.Cover.Strip403

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip403Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(403/840), (101/210)⟩, ⟨0, (1/2)⟩, strip403From0.certified 0 (by decide +kernel)⟩

def strip403Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(403/840), (101/210)⟩, ⟨(-1/2), 0⟩, strip403From0.certified 1 (by decide +kernel)⟩

def strip403Box0 : CountCover :=
  ⟨⟨⟨(403/840), (101/210)⟩, ⟨(-61837/100000), (55649/100000)⟩, (39/5000), (19881/20000), (29977/100000), (347/1250), (723/100000), (39/5000), (70152510097/70000000000), ⟨(1248975629/2500000000), (5001246727/10000000000)⟩, ⟨(-309262093857499/1000000000000000), (278314379110823/1000000000000000)⟩⟩,
   [⟨⟨(403/840), (101/210)⟩, [strip403Cell0, strip403Cell1]⟩]⟩

theorem strip403Box0_checked : strip403Box0.check 16 = true := by decide +kernel

def strip403Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip403Box0, strip403Box0_checked⟩]

end Sharp.Step16.CountPlacement
