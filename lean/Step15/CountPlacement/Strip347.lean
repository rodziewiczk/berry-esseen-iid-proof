module

public import Step15.Cover.Strip347

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip347Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(347/840), (29/70)⟩, ⟨(-1/2), 0⟩, strip347From0.certified 0 (by decide +kernel)⟩

def strip347Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(347/840), (29/70)⟩, ⟨0, (1/2)⟩, strip347From0.certified 1 (by decide +kernel)⟩

def strip347Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(347/840), (29/70)⟩, ⟨0, (1/2)⟩, strip347From0.certified 2 (by decide +kernel)⟩

def strip347Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(347/840), (29/70)⟩, ⟨(-1/2), 0⟩, strip347From0.certified 3 (by decide +kernel)⟩

def strip347Box0 : CountCover :=
  ⟨⟨⟨(347/840), (29/70)⟩, ⟨(-118477/100000), (41541/100000)⟩, (3591/50000), (23661/25000), (4283/12500), (9261/20000), (3507/50000), (3591/50000), (731398650873/700000000000), ⟨(38467941/78125000), (2487172397/5000000000)⟩, ⟨(-294672724079369/500000000000000), (103319628543777/500000000000000)⟩⟩,
   [⟨⟨(347/840), (29/70)⟩, [strip347Cell0, strip347Cell1]⟩]⟩

theorem strip347Box0_checked : strip347Box0.check 15 = true := by decide +kernel

def strip347Box1 : CountCover :=
  ⟨⟨⟨(347/840), (29/70)⟩, ⟨(2077/5000), (20479/25000)⟩, (1003/25000), (2423/2500), (3107/10000), (10631/25000), (783/20000), (1003/25000), (731398650873/700000000000), ⟨(38467941/78125000), (2476528457/5000000000)⟩, ⟨(79897913457/390625000000), (50716826270903/125000000000000)⟩⟩,
   [⟨⟨(347/840), (29/70)⟩, [strip347Cell2, strip347Cell3]⟩]⟩

theorem strip347Box1_checked : strip347Box1.check 15 = true := by decide +kernel

def strip347Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip347Box0, strip347Box0_checked⟩,
   ⟨strip347Box1, strip347Box1_checked⟩]

end Sharp.Step15.CountPlacement
