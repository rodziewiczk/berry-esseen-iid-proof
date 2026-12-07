module

public import Seventeen.Cover.Strip246

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip246Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(41/140), (247/840)⟩, ⟨(-13/16), (-3/4)⟩, strip246From0.certified 0 (by decide +kernel)⟩

def strip246Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(41/140), (247/840)⟩, ⟨(-3/4), (-1/2)⟩, strip246From0.certified 1 (by decide +kernel)⟩

def strip246Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(41/140), (247/840)⟩, ⟨(-1/2), 0⟩, strip246From0.certified 2 (by decide +kernel)⟩

def strip246Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(41/140), (247/840)⟩, ⟨(-1/2), 0⟩, strip246From0.certified 3 (by decide +kernel)⟩

def strip246Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(41/140), (247/840)⟩, ⟨0, (1/4)⟩, strip246From0.certified 4 (by decide +kernel)⟩

def strip246Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(41/140), (247/840)⟩, ⟨0, (1/2)⟩, strip246From0.certified 5 (by decide +kernel)⟩

def strip246Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(41/140), (247/840)⟩, ⟨(-1/2), 0⟩, strip246From0.certified 6 (by decide +kernel)⟩

def strip246Box0 : CountCover :=
  ⟨⟨⟨(41/140), (247/840)⟩, ⟨(-163259/100000), (-76129/100000)⟩, (3231/20000), (4567/5000), (4423/10000), (69677/100000), (3231/20000), (1059/10000), (4795127654604607169551513279412628826624476746837/3764345391494075841485473291017564533970000000000), ⟨(455073441/1000000000), (931850971/2000000000)⟩, ⟨(-152133057674489/200000000000000), (-34644285989889/100000000000000)⟩⟩,
   [⟨⟨(41/140), (247/840)⟩, [strip246Cell0, strip246Cell1, strip246Cell2]⟩]⟩

theorem strip246Box0_checked : strip246Box0.check 17 = true := by decide +kernel

def strip246Box1 : CountCover :=
  ⟨⟨⟨(41/140), (247/840)⟩, ⟨(-7613/10000), (7027/20000)⟩, (19251/100000), (89609/100000), (46383/100000), (35553/50000), (19251/100000), (12703/100000), (1788679317810859399923190588984492715331002623878611043277647/1406651005472657668865669660517306884636985614212720000000000), ⟨(455073441/1000000000), (2339378841/5000000000)⟩, ⟨(-17809691116533/50000000000000), (16438815115707/100000000000000)⟩⟩,
   [⟨⟨(41/140), (247/840)⟩, [strip246Cell3, strip246Cell4]⟩]⟩

theorem strip246Box1_checked : strip246Box1.check 17 = true := by decide +kernel

def strip246Box2 : CountCover :=
  ⟨⟨⟨(41/140), (247/840)⟩, ⟨(17567/50000), (64833/50000)⟩, (2479/20000), (46649/50000), (5029/12500), (32909/50000), (2479/20000), (329/4000), (14955134540876551614692034506128523906066259590022679/11704257986214272647083397953535965706415040000000000), ⟨(455073441/1000000000), (4635458913/10000000000)⟩, ⟨(7994275138047/50000000000000), (300530707706529/500000000000000)⟩⟩,
   [⟨⟨(41/140), (247/840)⟩, [strip246Cell5, strip246Cell6]⟩]⟩

theorem strip246Box2_checked : strip246Box2.check 17 = true := by decide +kernel

def strip246Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip246Box0, strip246Box0_checked⟩,
   ⟨strip246Box1, strip246Box1_checked⟩,
   ⟨strip246Box2, strip246Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
