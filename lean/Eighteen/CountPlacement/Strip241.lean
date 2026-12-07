module

public import Eighteen.Cover.Strip241

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip241Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(241/840), (121/420)⟩, ⟨(-3/4), (-1/2)⟩, strip241From0.certified 0 (by decide +kernel)⟩

def strip241Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(241/840), (121/420)⟩, ⟨(-1/2), (-3/8)⟩, strip241From0.certified 1 (by decide +kernel)⟩

def strip241Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(241/840), (121/420)⟩, ⟨(-3/8), (-1/4)⟩, strip241From0.certified 2 (by decide +kernel)⟩

def strip241Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(241/840), (121/420)⟩, ⟨(-1/4), 0⟩, strip241From0.certified 3 (by decide +kernel)⟩

def strip241Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(241/840), (121/420)⟩, ⟨(-1/2), 0⟩, strip241From0.certified 4 (by decide +kernel)⟩

def strip241Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(241/840), (121/420)⟩, ⟨0, (1/4)⟩, strip241From0.certified 5 (by decide +kernel)⟩

def strip241Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(241/840), (121/420)⟩, ⟨(1/4), (1/2)⟩, strip241From0.certified 6 (by decide +kernel)⟩

def strip241Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(241/840), (121/420)⟩, ⟨(1/4), (1/2)⟩, strip241From0.certified 7 (by decide +kernel)⟩

def strip241Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(241/840), (121/420)⟩, ⟨(-1/2), 0⟩, strip241From0.certified 8 (by decide +kernel)⟩

def strip241Box0 : CountCover :=
  ⟨⟨⟨(241/840), (121/420)⟩, ⟨(-36849/20000), (-75957/100000)⟩, (22933/100000), (17697/20000), (12447/25000), (15091/20000), (22933/100000), (7229/50000), (370054300597146239576572933127726715861759093871209664639761641/288723726500053532653988532468223943364933589986621300000000000), ⟨(4523167247/10000000000), (466730037/1000000000)⟩, ⟨(-17198535133413/20000000000000), (-343566214580379/1000000000000000)⟩⟩,
   [⟨⟨(241/840), (121/420)⟩, [strip241Cell0, strip241Cell1, strip241Cell2, strip241Cell3]⟩]⟩

theorem strip241Box0_checked : strip241Box0.check 18 = true := by decide +kernel

def strip241Box1 : CountCover :=
  ⟨⟨⟨(241/840), (121/420)⟩, ⟨(-37979/50000), (3233/10000)⟩, (16887/100000), (45749/50000), (21803/50000), (17137/25000), (16887/100000), (5429/50000), (31334831237991276708978157866315405586936855996999885496790003/24268800397774115606973595456082858428891250113045900000000000), ⟨(4523167247/10000000000), (4631177373/10000000000)⟩, ⟨(-175887485449167/500000000000000), (14972596446909/100000000000000)⟩⟩,
   [⟨⟨(241/840), (121/420)⟩, [strip241Cell4, strip241Cell5, strip241Cell6]⟩]⟩

theorem strip241Box1_checked : strip241Box1.check 18 = true := by decide +kernel

def strip241Box2 : CountCover :=
  ⟨⟨⟨(241/840), (121/420)⟩, ⟨(32329/100000), (74443/50000)⟩, (7819/50000), (92307/100000), (22853/50000), (14163/20000), (7819/50000), (2507/25000), (33954284620045254510805116140286459514048131395029/26361045931238495435181533878957353010700000000000), ⟨(4523167247/10000000000), (72244997/156250000)⟩, ⟨(146229473928263/1000000000000000), (5378134311671/7812500000000)⟩⟩,
   [⟨⟨(241/840), (121/420)⟩, [strip241Cell7, strip241Cell8]⟩]⟩

theorem strip241Box2_checked : strip241Box2.check 18 = true := by decide +kernel

def strip241Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip241Box0, strip241Box0_checked⟩,
   ⟨strip241Box1, strip241Box1_checked⟩,
   ⟨strip241Box2, strip241Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
