module

public import Step15.Cover.Strip353

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip353Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(353/840), (59/140)⟩, ⟨(-1/2), 0⟩, strip353From0.certified 0 (by decide +kernel)⟩

def strip353Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(353/840), (59/140)⟩, ⟨0, (1/2)⟩, strip353From0.certified 1 (by decide +kernel)⟩

def strip353Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(353/840), (59/140)⟩, ⟨(-1/2), 0⟩, strip353From0.certified 2 (by decide +kernel)⟩

def strip353Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(353/840), (59/140)⟩, ⟨(-1/2), 0⟩, strip353From0.certified 3 (by decide +kernel)⟩

def strip353Box0 : CountCover :=
  ⟨⟨⟨(353/840), (59/140)⟩, ⟨(-55327/50000), (8317/20000)⟩, (196/3125), (19059/20000), (33261/100000), (44041/100000), (6021/100000), (196/3125), (726309468901/700000000000), ⟨(2467985203/5000000000), (996007759/2000000000)⟩, ⟨(-55106121282193/100000000000000), (8283796531603/40000000000000)⟩⟩,
   [⟨⟨(353/840), (59/140)⟩, [strip353Cell0, strip353Cell1, strip353Cell2]⟩]⟩

theorem strip353Box0_checked : strip353Box0.check 15 = true := by decide +kernel

def strip353Box1 : CountCover :=
  ⟨⟨⟨(353/840), (59/140)⟩, ⟨(2599/6250), (3159/4000)⟩, (357/10000), (48633/50000), (30773/100000), (1641/4000), (3431/100000), (357/10000), (726309468901/700000000000), ⟨(2467985203/5000000000), (49619203/100000000)⟩, ⟨(6414293542597/31250000000000), (156747062277/400000000000)⟩⟩,
   [⟨⟨(353/840), (59/140)⟩, [strip353Cell3]⟩]⟩

theorem strip353Box1_checked : strip353Box1.check 15 = true := by decide +kernel

def strip353Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip353Box0, strip353Box0_checked⟩,
   ⟨strip353Box1, strip353Box1_checked⟩]

end Sharp.Step15.CountPlacement
