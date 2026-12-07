module

public import Step15.Cover.Strip220

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip220Cell0 : CountRectangle :=
  ⟨0, 3, ⟨(11/42), (21/80)⟩, ⟨(1/8), (3/16)⟩, strip220From0.certified 0 (by decide +kernel)⟩

def strip220Cell1 : CountRectangle :=
  ⟨1, 3, ⟨(21/80), (221/840)⟩, ⟨(1/8), (3/16)⟩, strip220From0.certified 1 (by decide +kernel)⟩

def strip220Cell2 : CountRectangle :=
  ⟨2, 3, ⟨(11/42), (881/3360)⟩, ⟨(3/16), (7/32)⟩, strip220From0.certified 2 (by decide +kernel)⟩

def strip220Cell3 : CountRectangle :=
  ⟨3, 3, ⟨(881/3360), (21/80)⟩, ⟨(3/16), (7/32)⟩, strip220From0.certified 3 (by decide +kernel)⟩

def strip220Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(11/42), (21/80)⟩, ⟨(-25/32), (-3/4)⟩, strip220From0.certified 4 (by decide +kernel)⟩

def strip220Cell5 : CountRectangle :=
  ⟨5, 3, ⟨(21/80), (883/3360)⟩, ⟨(3/16), (7/32)⟩, strip220From0.certified 5 (by decide +kernel)⟩

def strip220Cell6 : CountRectangle :=
  ⟨6, 3, ⟨(883/3360), (221/840)⟩, ⟨(3/16), (7/32)⟩, strip220From0.certified 6 (by decide +kernel)⟩

def strip220Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(21/80), (221/840)⟩, ⟨(-25/32), (-3/4)⟩, strip220From0.certified 7 (by decide +kernel)⟩

def strip220Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(11/42), (221/840)⟩, ⟨(-3/4), (-1/2)⟩, strip220From0.certified 8 (by decide +kernel)⟩

def strip220Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(11/42), (221/840)⟩, ⟨(-1/2), (-1/4)⟩, strip220From0.certified 9 (by decide +kernel)⟩

def strip220Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(11/42), (221/840)⟩, ⟨(-1/2), (-3/8)⟩, strip220From0.certified 10 (by decide +kernel)⟩

def strip220Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(11/42), (21/80)⟩, ⟨(-3/8), (-5/16)⟩, strip220From0.certified 11 (by decide +kernel)⟩

def strip220Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(21/80), (221/840)⟩, ⟨(-3/8), (-5/16)⟩, strip220From0.certified 12 (by decide +kernel)⟩

def strip220Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(11/42), (881/3360)⟩, ⟨(-5/16), (-9/32)⟩, strip220From0.certified 13 (by decide +kernel)⟩

def strip220Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(881/3360), (21/80)⟩, ⟨(-5/16), (-9/32)⟩, strip220From0.certified 14 (by decide +kernel)⟩

def strip220Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(11/42), (21/80)⟩, ⟨(-9/32), (-1/4)⟩, strip220From0.certified 15 (by decide +kernel)⟩

def strip220Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(21/80), (883/3360)⟩, ⟨(-5/16), (-9/32)⟩, strip220From16.certified 0 (by decide +kernel)⟩

def strip220Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(883/3360), (221/840)⟩, ⟨(-5/16), (-19/64)⟩, strip220From16.certified 1 (by decide +kernel)⟩

def strip220Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(883/3360), (221/840)⟩, ⟨(-19/64), (-9/32)⟩, strip220From16.certified 2 (by decide +kernel)⟩

def strip220Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(21/80), (221/840)⟩, ⟨(-9/32), (-1/4)⟩, strip220From16.certified 3 (by decide +kernel)⟩

def strip220Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(11/42), (221/840)⟩, ⟨(-1/4), (-1/8)⟩, strip220From16.certified 4 (by decide +kernel)⟩

def strip220Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(11/42), (221/840)⟩, ⟨(-1/8), 0⟩, strip220From16.certified 5 (by decide +kernel)⟩

def strip220Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(11/42), (221/840)⟩, ⟨0, (1/8)⟩, strip220From16.certified 6 (by decide +kernel)⟩

def strip220Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(11/42), (221/840)⟩, ⟨0, (1/8)⟩, strip220From16.certified 7 (by decide +kernel)⟩

def strip220Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(11/42), (221/840)⟩, ⟨(1/8), (3/16)⟩, strip220From16.certified 8 (by decide +kernel)⟩

def strip220Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(11/42), (21/80)⟩, ⟨(3/16), (1/4)⟩, strip220From16.certified 9 (by decide +kernel)⟩

def strip220Cell26 : CountRectangle :=
  ⟨26, 4, ⟨(21/80), (221/840)⟩, ⟨(3/16), (1/4)⟩, strip220From16.certified 10 (by decide +kernel)⟩

def strip220Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(11/42), (221/840)⟩, ⟨(-3/4), (-1/2)⟩, strip220From16.certified 11 (by decide +kernel)⟩

def strip220Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(11/42), (221/840)⟩, ⟨(-1/2), 0⟩, strip220From16.certified 12 (by decide +kernel)⟩

def strip220Box0 : CountCover :=
  ⟨⟨⟨(11/42), (221/840)⟩, ⟨(-86241/50000), (-80761/100000)⟩, (11523/50000), (86463/100000), (55813/100000), (10447/12500), (11523/50000), (6683/50000), (8584180347606731853079397720273165672769577219471/6373456373849721753231758235925908686128125000000), ⟨(1099177697/2500000000), (2287138681/5000000000)⟩, ⟨(-197245126988121/250000000000000), (-88770689987417/250000000000000)⟩⟩,
   [⟨⟨(11/42), (881/3360)⟩, [strip220Cell0, strip220Cell2, strip220Cell4, strip220Cell8, strip220Cell9]⟩,
    ⟨⟨(881/3360), (21/80)⟩, [strip220Cell0, strip220Cell3, strip220Cell4, strip220Cell8, strip220Cell9]⟩,
    ⟨⟨(21/80), (883/3360)⟩, [strip220Cell1, strip220Cell5, strip220Cell7, strip220Cell8, strip220Cell9]⟩,
    ⟨⟨(883/3360), (221/840)⟩, [strip220Cell1, strip220Cell6, strip220Cell7, strip220Cell8, strip220Cell9]⟩]⟩

theorem strip220Box0_checked : strip220Box0.check 15 = true := by decide +kernel

def strip220Box1 : CountCover :=
  ⟨⟨⟨(11/42), (221/840)⟩, ⟨(-40381/50000), (7551/20000)⟩, (12653/50000), (42457/50000), (1397/2500), (81093/100000), (12653/50000), (14751/100000), (169650120771927173282404332974807602029886014256997/126359428551359393549596066524522292253662500000000), ⟨(1099177697/2500000000), (183628669/400000000)⟩, ⟨(-7415109282889/20000000000000), (1386580079619/8000000000000)⟩⟩,
   [⟨⟨(11/42), (881/3360)⟩, [strip220Cell10, strip220Cell11, strip220Cell13, strip220Cell15, strip220Cell20, strip220Cell21, strip220Cell22]⟩,
    ⟨⟨(881/3360), (21/80)⟩, [strip220Cell10, strip220Cell11, strip220Cell14, strip220Cell15, strip220Cell20, strip220Cell21, strip220Cell22]⟩,
    ⟨⟨(21/80), (883/3360)⟩, [strip220Cell10, strip220Cell12, strip220Cell16, strip220Cell19, strip220Cell20, strip220Cell21, strip220Cell22]⟩,
    ⟨⟨(883/3360), (221/840)⟩, [strip220Cell10, strip220Cell12, strip220Cell17, strip220Cell18, strip220Cell19, strip220Cell20, strip220Cell21, strip220Cell22]⟩]⟩

theorem strip220Box1_checked : strip220Box1.check 15 = true := by decide +kernel

def strip220Box2 : CountCover :=
  ⟨⟨⟨(11/42), (221/840)⟩, ⟨(18877/50000), (15627/10000)⟩, (12653/50000), (42457/50000), (11333/20000), (83601/100000), (12653/50000), (14829/100000), (169650120771927173282404332974807602029886014256997/126359428551359393549596066524522292253662500000000), ⟨(1099177697/2500000000), (183628669/400000000)⟩, ⟨(20749177386269/125000000000000), (2869565210463/4000000000000)⟩⟩,
   [⟨⟨(11/42), (21/80)⟩, [strip220Cell23, strip220Cell24, strip220Cell25, strip220Cell27, strip220Cell28]⟩,
    ⟨⟨(21/80), (221/840)⟩, [strip220Cell23, strip220Cell24, strip220Cell26, strip220Cell27, strip220Cell28]⟩]⟩

theorem strip220Box2_checked : strip220Box2.check 15 = true := by decide +kernel

def strip220Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip220Box0, strip220Box0_checked⟩,
   ⟨strip220Box1, strip220Box1_checked⟩,
   ⟨strip220Box2, strip220Box2_checked⟩]

end Sharp.Step15.CountPlacement
