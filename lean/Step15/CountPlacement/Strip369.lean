module

public import Step15.Cover.Strip369

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip369Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(123/280), (37/84)⟩, ⟨0, (1/2)⟩, strip369From0.certified 0 (by decide +kernel)⟩

def strip369Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(123/280), (37/84)⟩, ⟨(-1/2), 0⟩, strip369From0.certified 1 (by decide +kernel)⟩

def strip369Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(123/280), (37/84)⟩, ⟨(-1/2), 0⟩, strip369From0.certified 2 (by decide +kernel)⟩

def strip369Box0 : CountCover :=
  ⟨⟨⟨(123/280), (37/84)⟩, ⟨(-95269/100000), (8481/20000)⟩, (179/4000), (96641/100000), (997/3125), (19607/50000), (2067/50000), (179/4000), (858006435331/840000000000), ⟨(4963000861/10000000000), (2497199679/5000000000)⟩, ⟨(-237905716218651/500000000000000), (21178750477599/100000000000000)⟩⟩,
   [⟨⟨(123/280), (37/84)⟩, [strip369Cell0, strip369Cell1]⟩]⟩

theorem strip369Box0_checked : strip369Box0.check 15 = true := by decide +kernel

def strip369Box1 : CountCover :=
  ⟨⟨⟨(123/280), (37/84)⟩, ⟨(10601/25000), (70981/100000)⟩, (2293/100000), (49119/50000), (6023/20000), (18369/50000), (2137/100000), (2293/100000), (858006435331/840000000000), ⟨(4963000861/10000000000), (995963017/2000000000)⟩, ⟨(52612772127461/250000000000000), (70694450909677/200000000000000)⟩⟩,
   [⟨⟨(123/280), (37/84)⟩, [strip369Cell2]⟩]⟩

theorem strip369Box1_checked : strip369Box1.check 15 = true := by decide +kernel

def strip369Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip369Box0, strip369Box0_checked⟩,
   ⟨strip369Box1, strip369Box1_checked⟩]

end Sharp.Step15.CountPlacement
