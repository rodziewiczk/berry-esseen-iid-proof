module

public import Step15.Cover.Strip272

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip272Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(34/105), (13/40)⟩, ⟨0, (1/8)⟩, strip272From0.certified 0 (by decide +kernel)⟩

def strip272Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(34/105), (109/336)⟩, ⟨(1/8), (5/32)⟩, strip272From0.certified 1 (by decide +kernel)⟩

def strip272Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(34/105), (363/1120)⟩, ⟨(5/32), (11/64)⟩, strip272From0.certified 2 (by decide +kernel)⟩

def strip272Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(34/105), (363/1120)⟩, ⟨(-53/64), (-13/16)⟩, strip272From0.certified 3 (by decide +kernel)⟩

def strip272Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(363/1120), (109/336)⟩, ⟨(5/32), (11/64)⟩, strip272From0.certified 4 (by decide +kernel)⟩

def strip272Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(363/1120), (109/336)⟩, ⟨(-53/64), (-13/16)⟩, strip272From0.certified 5 (by decide +kernel)⟩

def strip272Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(109/336), (13/40)⟩, ⟨(1/8), (5/32)⟩, strip272From0.certified 6 (by decide +kernel)⟩

def strip272Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(109/336), (1091/3360)⟩, ⟨(5/32), (11/64)⟩, strip272From0.certified 7 (by decide +kernel)⟩

def strip272Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(109/336), (1091/3360)⟩, ⟨(-53/64), (-13/16)⟩, strip272From0.certified 8 (by decide +kernel)⟩

def strip272Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(1091/3360), (13/40)⟩, ⟨(5/32), (11/64)⟩, strip272From0.certified 9 (by decide +kernel)⟩

def strip272Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(1091/3360), (13/40)⟩, ⟨(-53/64), (-13/16)⟩, strip272From0.certified 10 (by decide +kernel)⟩

def strip272Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(34/105), (109/336)⟩, ⟨(-13/16), (-3/4)⟩, strip272From0.certified 11 (by decide +kernel)⟩

def strip272Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(109/336), (13/40)⟩, ⟨(-13/16), (-3/4)⟩, strip272From0.certified 12 (by decide +kernel)⟩

def strip272Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(34/105), (13/40)⟩, ⟨(-3/4), (-1/2)⟩, strip272From0.certified 13 (by decide +kernel)⟩

def strip272Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(405159150276829/1250000000000000), (13/40)⟩, ⟨(-1/2), 0⟩, strip272From0.certified 14 (by decide +kernel)⟩

def strip272Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(34/105), (152313896212613/468750000000000)⟩, ⟨(-5/8), (-1/2)⟩, strip272From0.certified 15 (by decide +kernel)⟩

def strip272Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(34/105), (13/40)⟩, ⟨(-1/2), (-3/8)⟩, strip272From16.certified 0 (by decide +kernel)⟩

def strip272Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(34/105), (13/40)⟩, ⟨(-3/8), (-5/16)⟩, strip272From16.certified 1 (by decide +kernel)⟩

def strip272Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(34/105), (13/40)⟩, ⟨(-5/16), (-1/4)⟩, strip272From16.certified 2 (by decide +kernel)⟩

def strip272Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(34/105), (13/40)⟩, ⟨(-1/4), 0⟩, strip272From16.certified 3 (by decide +kernel)⟩

def strip272Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(34/105), (13/40)⟩, ⟨0, (1/8)⟩, strip272From16.certified 4 (by decide +kernel)⟩

def strip272Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(34/105), (13/40)⟩, ⟨0, (1/4)⟩, strip272From16.certified 5 (by decide +kernel)⟩

def strip272Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(34/105), (13/40)⟩, ⟨(1/4), (1/2)⟩, strip272From16.certified 6 (by decide +kernel)⟩

def strip272Cell23 : CountRectangle :=
  ⟨23, 6, ⟨(243068527071521/750000000000000), (13/40)⟩, ⟨(-1/2), 0⟩, strip272From16.certified 7 (by decide +kernel)⟩

def strip272Box0 : CountCover :=
  ⟨⟨⟨(34/105), (13/40)⟩, ⟨(-40357/25000), (-77343/100000)⟩, (2381/12500), (5477/6250), (23671/50000), (17859/25000), (2381/12500), (14179/100000), (1620606210611171579292472467315888778595546634254224761821427/1353797630161042845816804869463051227811553252841300000000000), ⟨(1169820809/2500000000), (2408701241/5000000000)⟩, ⟨(-97207955983037/125000000000000), (-90477450830487/250000000000000)⟩⟩,
   [⟨⟨(34/105), (363/1120)⟩, [strip272Cell0, strip272Cell1, strip272Cell2, strip272Cell3, strip272Cell11, strip272Cell13]⟩,
    ⟨⟨(363/1120), (405159150276829/1250000000000000)⟩, [strip272Cell0, strip272Cell1, strip272Cell4, strip272Cell5, strip272Cell11, strip272Cell13]⟩,
    ⟨⟨(405159150276829/1250000000000000), (109/336)⟩, [strip272Cell0, strip272Cell1, strip272Cell4, strip272Cell5, strip272Cell11, strip272Cell13, strip272Cell14]⟩,
    ⟨⟨(109/336), (1091/3360)⟩, [strip272Cell0, strip272Cell6, strip272Cell7, strip272Cell8, strip272Cell12, strip272Cell13, strip272Cell14]⟩,
    ⟨⟨(1091/3360), (13/40)⟩, [strip272Cell0, strip272Cell6, strip272Cell9, strip272Cell10, strip272Cell12, strip272Cell13, strip272Cell14]⟩]⟩

theorem strip272Box0_checked : strip272Box0.check 15 = true := by decide +kernel

def strip272Box1 : CountCover :=
  ⟨⟨⟨(34/105), (13/40)⟩, ⟨(-2417/3125), (40033/100000)⟩, (10879/50000), (10737/12500), (24609/50000), (72961/100000), (10879/50000), (4059/25000), (1277982355770881618938227043196030464054491766287096719587465865621/1068013824573277975483238218966628939948975355821923475980000000000), ⟨(1169820809/2500000000), (4836117589/10000000000)⟩, ⟨(-11688896212613/31250000000000), (193604295440437/1000000000000000)⟩⟩,
   [⟨⟨(34/105), (152313896212613/468750000000000)⟩, [strip272Cell15, strip272Cell16, strip272Cell17, strip272Cell18, strip272Cell19, strip272Cell20]⟩,
    ⟨⟨(152313896212613/468750000000000), (13/40)⟩, [strip272Cell16, strip272Cell17, strip272Cell18, strip272Cell19, strip272Cell20]⟩]⟩

theorem strip272Box1_checked : strip272Box1.check 15 = true := by decide +kernel

def strip272Box2 : CountCover :=
  ⟨⟨⟨(34/105), (13/40)⟩, ⟨(1251/3125), (6673/5000)⟩, (7203/50000), (18141/20000), (2661/6250), (33029/50000), (7203/50000), (10759/100000), (239658470183/200000000000), ⟨(1169820809/2500000000), (4785175023/10000000000)⟩, ⟨(1463445832059/7812500000000), (31931472928479/50000000000000)⟩⟩,
   [⟨⟨(34/105), (243068527071521/750000000000000)⟩, [strip272Cell21, strip272Cell22]⟩,
    ⟨⟨(243068527071521/750000000000000), (13/40)⟩, [strip272Cell21, strip272Cell22, strip272Cell23]⟩]⟩

theorem strip272Box2_checked : strip272Box2.check 15 = true := by decide +kernel

def strip272Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip272Box0, strip272Box0_checked⟩,
   ⟨strip272Box1, strip272Box1_checked⟩,
   ⟨strip272Box2, strip272Box2_checked⟩]

end Sharp.Step15.CountPlacement
