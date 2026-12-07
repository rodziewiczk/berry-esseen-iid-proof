module

public import Seventeen.Cover.Strip274

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip274Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(137/420), (55/168)⟩, ⟨(-1/2), 0⟩, strip274From0.certified 0 (by decide +kernel)⟩

def strip274Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(137/420), (55/168)⟩, ⟨0, (1/4)⟩, strip274From0.certified 1 (by decide +kernel)⟩

def strip274Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(137/420), (554580060701787/1700000000000000)⟩, ⟨(1/8), (3/16)⟩, strip274From0.certified 2 (by decide +kernel)⟩

def strip274Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(137/420), (55/168)⟩, ⟨(-13/16), (-3/4)⟩, strip274From0.certified 3 (by decide +kernel)⟩

def strip274Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(137/420), (55/168)⟩, ⟨(-3/4), (-1/2)⟩, strip274From0.certified 4 (by decide +kernel)⟩

def strip274Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(137/420), (55/168)⟩, ⟨(-1/2), 0⟩, strip274From0.certified 5 (by decide +kernel)⟩

def strip274Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(137/420), (55/168)⟩, ⟨(-1/2), 0⟩, strip274From0.certified 6 (by decide +kernel)⟩

def strip274Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(137/420), (55/168)⟩, ⟨0, (1/2)⟩, strip274From0.certified 7 (by decide +kernel)⟩

def strip274Box0 : CountCover :=
  ⟨⟨⟨(137/420), (55/168)⟩, ⟨(-7669/5000), (-18711/25000)⟩, (12309/100000), (92879/100000), (4791/12500), (61023/100000), (12309/100000), (9377/100000), (667805993419/560000000000), ⟨(2344089639/5000000000), (596137637/1250000000)⟩, ⟨(-4571779538153/6250000000000), (-43860261235329/125000000000000)⟩⟩,
   [⟨⟨(137/420), (55/168)⟩, [strip274Cell0, strip274Cell1]⟩]⟩

theorem strip274Box0_checked : strip274Box0.check 17 = true := by decide +kernel

def strip274Box1 : CountCover :=
  ⟨⟨⟨(137/420), (55/168)⟩, ⟨(-14969/20000), (4499/12500)⟩, (3051/20000), (91197/100000), (20121/50000), (62939/100000), (3051/20000), (11523/100000), (667805993419/560000000000), ⟨(2344089639/5000000000), (2393617523/5000000000)⟩, ⟨(-35830060701787/100000000000000), (10768885235977/62500000000000)⟩⟩,
   [⟨⟨(137/420), (554580060701787/1700000000000000)⟩, [strip274Cell2, strip274Cell3, strip274Cell4, strip274Cell5]⟩,
    ⟨⟨(554580060701787/1700000000000000), (55/168)⟩, [strip274Cell3, strip274Cell4, strip274Cell5]⟩]⟩

theorem strip274Box1_checked : strip274Box1.check 17 = true := by decide +kernel

def strip274Box2 : CountCover :=
  ⟨⟨⟨(137/420), (55/168)⟩, ⟨(35991/100000), (68967/50000)⟩, (14303/100000), (46017/50000), (10767/25000), (1641/2500), (14303/100000), (5411/50000), (667805993419/560000000000), ⟨(2344089639/5000000000), (4781382581/10000000000)⟩, ⟨(84366130197249/500000000000000), (329757612463827/500000000000000)⟩⟩,
   [⟨⟨(137/420), (55/168)⟩, [strip274Cell6, strip274Cell7]⟩]⟩

theorem strip274Box2_checked : strip274Box2.check 17 = true := by decide +kernel

def strip274Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip274Box0, strip274Box0_checked⟩,
   ⟨strip274Box1, strip274Box1_checked⟩,
   ⟨strip274Box2, strip274Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
