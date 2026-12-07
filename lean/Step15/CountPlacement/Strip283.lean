module

public import Step15.Cover.Strip283

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip283Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(283/840), (71/210)⟩, ⟨(-3/4), (-1/2)⟩, strip283From0.certified 0 (by decide +kernel)⟩

def strip283Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(283/840), (71/210)⟩, ⟨(-1/2), 0⟩, strip283From0.certified 1 (by decide +kernel)⟩

def strip283Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(283/840), (71/210)⟩, ⟨(-1/2), (-1/4)⟩, strip283From0.certified 2 (by decide +kernel)⟩

def strip283Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(283/840), (71/210)⟩, ⟨(-1/4), 0⟩, strip283From0.certified 3 (by decide +kernel)⟩

def strip283Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(283/840), (27/80)⟩, ⟨0, (1/16)⟩, strip283From0.certified 4 (by decide +kernel)⟩

def strip283Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(27/80), (71/210)⟩, ⟨0, (1/16)⟩, strip283From0.certified 5 (by decide +kernel)⟩

def strip283Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(283/840), (27/80)⟩, ⟨(1/16), (3/32)⟩, strip283From0.certified 6 (by decide +kernel)⟩

def strip283Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(283/840), (1133/3360)⟩, ⟨(3/32), (1/8)⟩, strip283From0.certified 7 (by decide +kernel)⟩

def strip283Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(1133/3360), (27/80)⟩, ⟨(3/32), (1/8)⟩, strip283From0.certified 8 (by decide +kernel)⟩

def strip283Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(27/80), (71/210)⟩, ⟨(1/16), (3/32)⟩, strip283From0.certified 9 (by decide +kernel)⟩

def strip283Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(27/80), (227/672)⟩, ⟨(3/32), (1/8)⟩, strip283From0.certified 10 (by decide +kernel)⟩

def strip283Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(227/672), (71/210)⟩, ⟨(3/32), (1/8)⟩, strip283From0.certified 11 (by decide +kernel)⟩

def strip283Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(283/840), (1133/3360)⟩, ⟨(1/8), (5/32)⟩, strip283From0.certified 12 (by decide +kernel)⟩

def strip283Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(1133/3360), (27/80)⟩, ⟨(1/8), (5/32)⟩, strip283From0.certified 13 (by decide +kernel)⟩

def strip283Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(283/840), (1133/3360)⟩, ⟨(5/32), (3/16)⟩, strip283From0.certified 14 (by decide +kernel)⟩

def strip283Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(1133/3360), (27/80)⟩, ⟨(5/32), (3/16)⟩, strip283From0.certified 15 (by decide +kernel)⟩

def strip283Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(27/80), (227/672)⟩, ⟨(1/8), (5/32)⟩, strip283From16.certified 0 (by decide +kernel)⟩

def strip283Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(227/672), (71/210)⟩, ⟨(1/8), (5/32)⟩, strip283From16.certified 1 (by decide +kernel)⟩

def strip283Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(27/80), (227/672)⟩, ⟨(5/32), (3/16)⟩, strip283From16.certified 2 (by decide +kernel)⟩

def strip283Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(227/672), (71/210)⟩, ⟨(5/32), (3/16)⟩, strip283From16.certified 3 (by decide +kernel)⟩

def strip283Cell20 : CountRectangle :=
  ⟨20, 6, ⟨(283/840), (71/210)⟩, ⟨(-13/16), (-3/4)⟩, strip283From16.certified 4 (by decide +kernel)⟩

def strip283Cell21 : CountRectangle :=
  ⟨21, 6, ⟨(84251364261197/250000000000000), (71/210)⟩, ⟨(-3/4), (-1/2)⟩, strip283From16.certified 5 (by decide +kernel)⟩

def strip283Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(283/840), (71/210)⟩, ⟨0, (1/2)⟩, strip283From16.certified 6 (by decide +kernel)⟩

def strip283Cell23 : CountRectangle :=
  ⟨23, 6, ⟨(283/840), (71/210)⟩, ⟨(-1/2), 0⟩, strip283From16.certified 7 (by decide +kernel)⟩

def strip283Box0 : CountCover :=
  ⟨⟨⟨(283/840), (71/210)⟩, ⟨(-78889/50000), (-7727/10000)⟩, (1987/12500), (22367/25000), (10877/25000), (823/1250), (1987/12500), (12467/100000), (87582700709/75000000000), ⟨(4726520319/10000000000), (4841324007/10000000000)⟩, ⟨(-381927209588223/500000000000000), (-36521822504913/100000000000000)⟩⟩,
   [⟨⟨(283/840), (71/210)⟩, [strip283Cell0, strip283Cell1]⟩]⟩

theorem strip283Box0_checked : strip283Box0.check 15 = true := by decide +kernel

def strip283Box1 : CountCover :=
  ⟨⟨⟨(283/840), (71/210)⟩, ⟨(-77271/100000), (20041/50000)⟩, (19049/100000), (21849/25000), (9153/20000), (68253/100000), (19049/100000), (7431/50000), (87582700709/75000000000), ⟨(4726520319/10000000000), (486298449/1000000000)⟩, ⟨(-37576767452679/100000000000000), (9745907216409/50000000000000)⟩⟩,
   [⟨⟨(283/840), (84251364261197/250000000000000)⟩, [strip283Cell2, strip283Cell3, strip283Cell4, strip283Cell6, strip283Cell7, strip283Cell12, strip283Cell14, strip283Cell20]⟩,
    ⟨⟨(84251364261197/250000000000000), (1133/3360)⟩, [strip283Cell2, strip283Cell3, strip283Cell4, strip283Cell6, strip283Cell7, strip283Cell12, strip283Cell14, strip283Cell20, strip283Cell21]⟩,
    ⟨⟨(1133/3360), (27/80)⟩, [strip283Cell2, strip283Cell3, strip283Cell4, strip283Cell6, strip283Cell8, strip283Cell13, strip283Cell15, strip283Cell20, strip283Cell21]⟩,
    ⟨⟨(27/80), (227/672)⟩, [strip283Cell2, strip283Cell3, strip283Cell5, strip283Cell9, strip283Cell10, strip283Cell16, strip283Cell18, strip283Cell20, strip283Cell21]⟩,
    ⟨⟨(227/672), (71/210)⟩, [strip283Cell2, strip283Cell3, strip283Cell5, strip283Cell9, strip283Cell11, strip283Cell17, strip283Cell19, strip283Cell20, strip283Cell21]⟩]⟩

theorem strip283Box1_checked : strip283Box1.check 15 = true := by decide +kernel

def strip283Box2 : CountCover :=
  ⟨⟨⟨(283/840), (71/210)⟩, ⟨(40081/100000), (3746/3125)⟩, (9/80), (18499/20000), (38589/100000), (60499/100000), (9/80), (2231/25000), (87582700709/75000000000), ⟨(4726520319/10000000000), (4809229129/10000000000)⟩, ⟨(189443660905839/1000000000000000), (9007686158617/15625000000000)⟩⟩,
   [⟨⟨(283/840), (71/210)⟩, [strip283Cell22, strip283Cell23]⟩]⟩

theorem strip283Box2_checked : strip283Box2.check 15 = true := by decide +kernel

def strip283Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip283Box0, strip283Box0_checked⟩,
   ⟨strip283Box1, strip283Box1_checked⟩,
   ⟨strip283Box2, strip283Box2_checked⟩]

end Sharp.Step15.CountPlacement
