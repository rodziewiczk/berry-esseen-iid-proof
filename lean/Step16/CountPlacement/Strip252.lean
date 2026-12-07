module

public import Step16.Cover.Strip252

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip252Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(3/10), (253/840)⟩, ⟨0, (1/8)⟩, strip252From0.certified 0 (by decide +kernel)⟩

def strip252Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(3/10), (101/336)⟩, ⟨(1/8), (5/32)⟩, strip252From0.certified 1 (by decide +kernel)⟩

def strip252Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(3/10), (1009/3360)⟩, ⟨(5/32), (3/16)⟩, strip252From0.certified 2 (by decide +kernel)⟩

def strip252Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(1009/3360), (101/336)⟩, ⟨(5/32), (3/16)⟩, strip252From0.certified 3 (by decide +kernel)⟩

def strip252Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(101/336), (253/840)⟩, ⟨(1/8), (5/32)⟩, strip252From0.certified 4 (by decide +kernel)⟩

def strip252Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(101/336), (337/1120)⟩, ⟨(5/32), (3/16)⟩, strip252From0.certified 5 (by decide +kernel)⟩

def strip252Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(337/1120), (253/840)⟩, ⟨(5/32), (3/16)⟩, strip252From0.certified 6 (by decide +kernel)⟩

def strip252Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(3/10), (101/336)⟩, ⟨(-13/16), (-3/4)⟩, strip252From0.certified 7 (by decide +kernel)⟩

def strip252Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(101/336), (253/840)⟩, ⟨(-13/16), (-3/4)⟩, strip252From0.certified 8 (by decide +kernel)⟩

def strip252Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(3/10), (253/840)⟩, ⟨(-3/4), (-1/2)⟩, strip252From0.certified 9 (by decide +kernel)⟩

def strip252Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(3/10), (253/840)⟩, ⟨(-5/8), (-1/2)⟩, strip252From0.certified 10 (by decide +kernel)⟩

def strip252Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(3/10), (253/840)⟩, ⟨(-1/2), (-3/8)⟩, strip252From0.certified 11 (by decide +kernel)⟩

def strip252Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(3/10), (253/840)⟩, ⟨(-3/8), (-1/4)⟩, strip252From0.certified 12 (by decide +kernel)⟩

def strip252Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(3/10), (253/840)⟩, ⟨(-1/4), 0⟩, strip252From0.certified 13 (by decide +kernel)⟩

def strip252Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(3/10), (253/840)⟩, ⟨(-1/2), 0⟩, strip252From0.certified 14 (by decide +kernel)⟩

def strip252Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(3/10), (253/840)⟩, ⟨0, (1/4)⟩, strip252From0.certified 15 (by decide +kernel)⟩

def strip252Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(3/10), (253/840)⟩, ⟨(1/4), (1/2)⟩, strip252From16.certified 0 (by decide +kernel)⟩

def strip252Box0 : CountCover :=
  ⟨⟨⟨(3/10), (253/840)⟩, ⟨(-82537/50000), (-77291/100000)⟩, (9401/50000), (44557/50000), (11867/25000), (14579/20000), (9401/50000), (127/1000), (1118180915420736477055248610391423544024134594507450327489/893405581623820528906152318583582816977967216025000000000), ⟨(2291287847/5000000000), (1178521381/2500000000)⟩, ⟨(-97271619223597/125000000000000), (-177095928982477/500000000000000)⟩⟩,
   [⟨⟨(3/10), (1009/3360)⟩, [strip252Cell0, strip252Cell1, strip252Cell2, strip252Cell7, strip252Cell9]⟩,
    ⟨⟨(1009/3360), (101/336)⟩, [strip252Cell0, strip252Cell1, strip252Cell3, strip252Cell7, strip252Cell9]⟩,
    ⟨⟨(101/336), (337/1120)⟩, [strip252Cell0, strip252Cell4, strip252Cell5, strip252Cell8, strip252Cell9]⟩,
    ⟨⟨(337/1120), (253/840)⟩, [strip252Cell0, strip252Cell4, strip252Cell6, strip252Cell8, strip252Cell9]⟩]⟩

theorem strip252Box0_checked : strip252Box0.check 16 = true := by decide +kernel

def strip252Box1 : CountCover :=
  ⟨⟨⟨(3/10), (253/840)⟩, ⟨(-19323/25000), (36093/100000)⟩, (11157/50000), (86891/100000), (1567/3125), (74899/100000), (11157/50000), (7649/50000), (24254441927757208672124768268693963304903773925287001433381/19413591769294103122254876808219291123939100164725000000000), ⟨(2291287847/5000000000), (4737309609/10000000000)⟩, ⟨(-91539033574707/250000000000000), (170983715717637/1000000000000000)⟩⟩,
   [⟨⟨(3/10), (253/840)⟩, [strip252Cell10, strip252Cell11, strip252Cell12, strip252Cell13]⟩]⟩

theorem strip252Box1_checked : strip252Box1.check 16 = true := by decide +kernel

def strip252Box2 : CountCover :=
  ⟨⟨⟨(3/10), (253/840)⟩, ⟨(9023/25000), (141569/100000)⟩, (15923/100000), (9081/10000), (44481/100000), (69607/100000), (15923/100000), (43/400), (206948231960170385684656681197629112542369573783/164982309050009774360243319568411817175000000000), ⟨(2291287847/5000000000), (4694961643/10000000000)⟩, ⟨(20674290243481/125000000000000), (664661024837867/1000000000000000)⟩⟩,
   [⟨⟨(3/10), (253/840)⟩, [strip252Cell14, strip252Cell15, strip252Cell16]⟩]⟩

theorem strip252Box2_checked : strip252Box2.check 16 = true := by decide +kernel

def strip252Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip252Box0, strip252Box0_checked⟩,
   ⟨strip252Box1, strip252Box1_checked⟩,
   ⟨strip252Box2, strip252Box2_checked⟩]

end Sharp.Step16.CountPlacement
