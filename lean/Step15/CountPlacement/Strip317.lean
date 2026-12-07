module

public import Step15.Cover.Strip317

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip317Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(317/840), (53/140)⟩, ⟨0, (1/2)⟩, strip317From0.certified 0 (by decide +kernel)⟩

def strip317Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(317/840), (53/140)⟩, ⟨(1/4), (1/2)⟩, strip317From0.certified 1 (by decide +kernel)⟩

def strip317Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(317/840), (53/140)⟩, ⟨(-1/2), 0⟩, strip317From0.certified 2 (by decide +kernel)⟩

def strip317Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(317/840), (53/140)⟩, ⟨(-1/2), 0⟩, strip317From0.certified 3 (by decide +kernel)⟩

def strip317Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(317/840), (53/140)⟩, ⟨0, (1/2)⟩, strip317From0.certified 4 (by decide +kernel)⟩

def strip317Box0 : CountCover :=
  ⟨⟨⟨(317/840), (53/140)⟩, ⟨(-8323/6250), (-38197/50000)⟩, (47/625), (11817/12500), (34397/100000), (50767/100000), (47/625), (1727/25000), (1528326365267/1400000000000), ⟨(2423657201/5000000000), (4901718427/10000000000)⟩, ⟨(-40797002467921/62500000000000), (-92576434106597/250000000000000)⟩⟩,
   [⟨⟨(317/840), (53/140)⟩, [strip317Cell0]⟩]⟩

theorem strip317Box0_checked : strip317Box0.check 15 = true := by decide +kernel

def strip317Box1 : CountCover :=
  ⟨⟨⟨(317/840), (53/140)⟩, ⟨(-15279/20000), (20333/50000)⟩, (1169/10000), (18317/20000), (7533/20000), (55083/100000), (1169/10000), (5347/50000), (1528326365267/1400000000000), ⟨(2423657201/5000000000), (2464997137/5000000000)⟩, ⟨(-37662691256223/100000000000000), (50120786786621/250000000000000)⟩⟩,
   [⟨⟨(317/840), (53/140)⟩, [strip317Cell1, strip317Cell2]⟩]⟩

theorem strip317Box1_checked : strip317Box1.check 15 = true := by decide +kernel

def strip317Box2 : CountCover :=
  ⟨⟨⟨(317/840), (53/140)⟩, ⟨(8133/20000), (779/800)⟩, (267/4000), (95109/100000), (33233/100000), (24977/50000), (267/4000), (3087/50000), (1528326365267/1400000000000), ⟨(2423657201/5000000000), (4895968771/10000000000)⟩, ⟨(19711604015733/100000000000000), (3813959672609/8000000000000)⟩⟩,
   [⟨⟨(317/840), (53/140)⟩, [strip317Cell3, strip317Cell4]⟩]⟩

theorem strip317Box2_checked : strip317Box2.check 15 = true := by decide +kernel

def strip317Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip317Box0, strip317Box0_checked⟩,
   ⟨strip317Box1, strip317Box1_checked⟩,
   ⟨strip317Box2, strip317Box2_checked⟩]

end Sharp.Step15.CountPlacement
