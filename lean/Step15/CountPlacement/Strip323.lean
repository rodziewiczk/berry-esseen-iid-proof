module

public import Step15.Cover.Strip323

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip323Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(323/840), (27/70)⟩, ⟨0, (1/2)⟩, strip323From0.certified 0 (by decide +kernel)⟩

def strip323Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(323/840), (27/70)⟩, ⟨0, (1/2)⟩, strip323From0.certified 1 (by decide +kernel)⟩

def strip323Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(323/840), (27/70)⟩, ⟨(-1/2), 0⟩, strip323From0.certified 2 (by decide +kernel)⟩

def strip323Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(323/840), (27/70)⟩, ⟨(-1/2), 0⟩, strip323From0.certified 3 (by decide +kernel)⟩

def strip323Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(323/840), (27/70)⟩, ⟨0, (1/2)⟩, strip323From0.certified 4 (by decide +kernel)⟩

def strip323Box0 : CountCover :=
  ⟨⟨⟨(323/840), (27/70)⟩, ⟨(-13901/10000), (-38197/50000)⟩, (2107/25000), (93969/100000), (18121/50000), (51923/100000), (2107/25000), (7887/100000), (47287550759/43750000000), ⟨(4864825273/10000000000), (615626513/1250000000)⟩, ⟨(-8557824157213/12500000000000), (-185821730952781/500000000000000)⟩⟩,
   [⟨⟨(323/840), (27/70)⟩, [strip323Cell0]⟩]⟩

theorem strip323Box0_checked : strip323Box0.check 15 = true := by decide +kernel

def strip323Box1 : CountCover :=
  ⟨⟨⟨(323/840), (27/70)⟩, ⟨(-15279/20000), (20333/50000)⟩, (10589/100000), (11533/12500), (7327/20000), (5301/10000), (10589/100000), (4971/50000), (47287550759/43750000000), ⟨(4864825273/10000000000), (617452059/1250000000)⟩, ⟨(-9434050009461/25000000000000), (12554652715647/62500000000000)⟩⟩,
   [⟨⟨(323/840), (27/70)⟩, [strip323Cell1, strip323Cell2]⟩]⟩

theorem strip323Box1_checked : strip323Box1.check 15 = true := by decide +kernel

def strip323Box2 : CountCover :=
  ⟨⟨⟨(323/840), (27/70)⟩, ⟨(8133/20000), (4711/5000)⟩, (6097/100000), (19093/20000), (6541/20000), (12129/25000), (6097/100000), (2887/50000), (47287550759/43750000000), ⟨(4864825273/10000000000), (2454605071/5000000000)⟩, ⟨(39565623945309/200000000000000), (11563644489481/25000000000000)⟩⟩,
   [⟨⟨(323/840), (27/70)⟩, [strip323Cell3, strip323Cell4]⟩]⟩

theorem strip323Box2_checked : strip323Box2.check 15 = true := by decide +kernel

def strip323Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip323Box0, strip323Box0_checked⟩,
   ⟨strip323Box1, strip323Box1_checked⟩,
   ⟨strip323Box2, strip323Box2_checked⟩]

end Sharp.Step15.CountPlacement
