module

public import Step15.Cover.Strip321

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip321Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(107/280), (23/60)⟩, ⟨0, (1/2)⟩, strip321From0.certified 0 (by decide +kernel)⟩

def strip321Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(107/280), (23/60)⟩, ⟨(1/4), (1/2)⟩, strip321From0.certified 1 (by decide +kernel)⟩

def strip321Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(107/280), (23/60)⟩, ⟨(-1/2), 0⟩, strip321From0.certified 2 (by decide +kernel)⟩

def strip321Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(107/280), (23/60)⟩, ⟨(1/4), (1/2)⟩, strip321From0.certified 3 (by decide +kernel)⟩

def strip321Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(107/280), (23/60)⟩, ⟨(-1/2), 0⟩, strip321From0.certified 4 (by decide +kernel)⟩

def strip321Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(107/280), (23/60)⟩, ⟨(-1/2), 0⟩, strip321From0.certified 5 (by decide +kernel)⟩

def strip321Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(107/280), (23/60)⟩, ⟨0, (1/2)⟩, strip321From0.certified 6 (by decide +kernel)⟩

def strip321Box0 : CountCover :=
  ⟨⟨⟨(107/280), (23/60)⟩, ⟨(-147651/100000), (-38197/50000)⟩, (9907/100000), (92997/100000), (1903/5000), (54133/100000), (9907/100000), (9189/100000), (650626020487/600000000000), ⟨(971822399/2000000000), (1232359413/2500000000)⟩, ⟨(-181959099688863/250000000000000), (-37120700174603/100000000000000)⟩⟩,
   [⟨⟨(107/280), (23/60)⟩, [strip321Cell0]⟩]⟩

theorem strip321Box0_checked : strip321Box0.check 15 = true := by decide +kernel

def strip321Box1 : CountCover :=
  ⟨⟨⟨(107/280), (23/60)⟩, ⟨(-15279/20000), (20333/50000)⟩, (10999/100000), (92003/100000), (9257/25000), (53697/100000), (10999/100000), (64/625), (650626020487/600000000000), ⟨(971822399/2000000000), (4936816339/10000000000)⟩, ⟨(-75429616843581/200000000000000), (100380286620887/500000000000000)⟩⟩,
   [⟨⟨(107/280), (23/60)⟩, [strip321Cell1, strip321Cell2]⟩]⟩

theorem strip321Box1_checked : strip321Box1.check 15 = true := by decide +kernel

def strip321Box2 : CountCover :=
  ⟨⟨⟨(107/280), (23/60)⟩, ⟨(-15279/20000), (20333/50000)⟩, (3253/20000), (89017/100000), (12589/25000), (14181/20000), (3253/20000), (3951/25000), (42083/32000), ⟨(971822399/2000000000), (497224519/1000000000)⟩, ⟨(-7597093425801/20000000000000), (10110066144827/50000000000000)⟩⟩,
   [⟨⟨(107/280), (23/60)⟩, [strip321Cell3, strip321Cell4]⟩]⟩

theorem strip321Box2_checked : strip321Box2.check 15 = true := by decide +kernel

def strip321Box3 : CountCover :=
  ⟨⟨⟨(107/280), (23/60)⟩, ⟨(8133/20000), (95297/100000)⟩, (1573/25000), (95343/100000), (32917/100000), (6123/12500), (1573/25000), (1183/20000), (650626020487/600000000000), ⟨(971822399/2000000000), (4904931759/10000000000)⟩, ⟨(7903831571067/40000000000000), (467425281837423/1000000000000000)⟩⟩,
   [⟨⟨(107/280), (23/60)⟩, [strip321Cell5, strip321Cell6]⟩]⟩

theorem strip321Box3_checked : strip321Box3.check 15 = true := by decide +kernel

def strip321Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip321Box0, strip321Box0_checked⟩,
   ⟨strip321Box1, strip321Box1_checked⟩,
   ⟨strip321Box2, strip321Box2_checked⟩,
   ⟨strip321Box3, strip321Box3_checked⟩]

end Sharp.Step15.CountPlacement
