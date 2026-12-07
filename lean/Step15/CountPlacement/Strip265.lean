module

public import Step15.Cover.Strip265

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip265Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(53/168), (19/60)⟩, ⟨(-1/2), 0⟩, strip265From0.certified 0 (by decide +kernel)⟩

def strip265Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(53/168), (19/60)⟩, ⟨0, (1/16)⟩, strip265From0.certified 1 (by decide +kernel)⟩

def strip265Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(53/168), (177/560)⟩, ⟨(1/16), (1/8)⟩, strip265From0.certified 2 (by decide +kernel)⟩

def strip265Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(177/560), (19/60)⟩, ⟨(1/16), (1/8)⟩, strip265From0.certified 3 (by decide +kernel)⟩

def strip265Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(53/168), (177/560)⟩, ⟨(1/8), (3/16)⟩, strip265From0.certified 4 (by decide +kernel)⟩

def strip265Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(177/560), (19/60)⟩, ⟨(1/8), (3/16)⟩, strip265From0.certified 5 (by decide +kernel)⟩

def strip265Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(53/168), (19/60)⟩, ⟨(-13/16), (-3/4)⟩, strip265From0.certified 6 (by decide +kernel)⟩

def strip265Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(53/168), (19/60)⟩, ⟨(-3/4), (-1/2)⟩, strip265From0.certified 7 (by decide +kernel)⟩

def strip265Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(53/168), (19/60)⟩, ⟨(-1/2), 0⟩, strip265From0.certified 8 (by decide +kernel)⟩

def strip265Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(53/168), (19/60)⟩, ⟨0, (1/16)⟩, strip265From0.certified 9 (by decide +kernel)⟩

def strip265Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(53/168), (177/560)⟩, ⟨(1/16), (1/8)⟩, strip265From0.certified 10 (by decide +kernel)⟩

def strip265Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(177/560), (19/60)⟩, ⟨(1/16), (1/8)⟩, strip265From0.certified 11 (by decide +kernel)⟩

def strip265Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(53/168), (177/560)⟩, ⟨(1/8), (5/32)⟩, strip265From0.certified 12 (by decide +kernel)⟩

def strip265Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(53/168), (1061/3360)⟩, ⟨(5/32), (3/16)⟩, strip265From0.certified 13 (by decide +kernel)⟩

def strip265Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(1061/3360), (177/560)⟩, ⟨(5/32), (11/64)⟩, strip265From0.certified 14 (by decide +kernel)⟩

def strip265Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(1061/3360), (177/560)⟩, ⟨(-53/64), (-13/16)⟩, strip265From0.certified 15 (by decide +kernel)⟩

def strip265Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(177/560), (19/60)⟩, ⟨(1/8), (5/32)⟩, strip265From16.certified 0 (by decide +kernel)⟩

def strip265Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(177/560), (1063/3360)⟩, ⟨(5/32), (11/64)⟩, strip265From16.certified 1 (by decide +kernel)⟩

def strip265Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(177/560), (1063/3360)⟩, ⟨(-53/64), (-13/16)⟩, strip265From16.certified 2 (by decide +kernel)⟩

def strip265Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(1063/3360), (19/60)⟩, ⟨(5/32), (11/64)⟩, strip265From16.certified 3 (by decide +kernel)⟩

def strip265Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(1063/3360), (19/60)⟩, ⟨(-53/64), (-13/16)⟩, strip265From16.certified 4 (by decide +kernel)⟩

def strip265Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(53/168), (177/560)⟩, ⟨(-13/16), (-3/4)⟩, strip265From16.certified 5 (by decide +kernel)⟩

def strip265Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(177/560), (19/60)⟩, ⟨(-13/16), (-3/4)⟩, strip265From16.certified 6 (by decide +kernel)⟩

def strip265Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(53/168), (19/60)⟩, ⟨(-3/4), (-1/2)⟩, strip265From16.certified 7 (by decide +kernel)⟩

def strip265Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(53/168), (59373445731193/187500000000000)⟩, ⟨(-11/16), (-5/8)⟩, strip265From16.certified 8 (by decide +kernel)⟩

def strip265Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(53/168), (19/60)⟩, ⟨(-5/8), (-1/2)⟩, strip265From16.certified 9 (by decide +kernel)⟩

def strip265Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(53/168), (19/60)⟩, ⟨(-1/2), (-3/8)⟩, strip265From16.certified 10 (by decide +kernel)⟩

def strip265Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(53/168), (19/60)⟩, ⟨(-3/8), (-5/16)⟩, strip265From16.certified 11 (by decide +kernel)⟩

def strip265Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(53/168), (177/560)⟩, ⟨(-5/16), (-9/32)⟩, strip265From16.certified 12 (by decide +kernel)⟩

def strip265Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(53/168), (177/560)⟩, ⟨(-9/32), (-1/4)⟩, strip265From16.certified 13 (by decide +kernel)⟩

def strip265Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(177/560), (19/60)⟩, ⟨(-5/16), (-9/32)⟩, strip265From16.certified 14 (by decide +kernel)⟩

def strip265Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(177/560), (19/60)⟩, ⟨(-9/32), (-1/4)⟩, strip265From16.certified 15 (by decide +kernel)⟩

def strip265Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(53/168), (19/60)⟩, ⟨(-1/4), 0⟩, strip265From32.certified 0 (by decide +kernel)⟩

def strip265Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(53/168), (19/60)⟩, ⟨(-1/4), 0⟩, strip265From32.certified 1 (by decide +kernel)⟩

def strip265Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(53/168), (19/60)⟩, ⟨0, (1/4)⟩, strip265From32.certified 2 (by decide +kernel)⟩

def strip265Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(53/168), (19/60)⟩, ⟨(1/4), (1/2)⟩, strip265From32.certified 3 (by decide +kernel)⟩

def strip265Box0 : CountCover :=
  ⟨⟨⟨(53/168), (19/60)⟩, ⟨(-82479/50000), (-3111/4000)⟩, (8513/50000), (89101/100000), (23193/50000), (3561/5000), (8513/50000), (1601/12500), (121937070917/100000000000), ⟨(4647052439/10000000000), (4772206571/10000000000)⟩, ⟨(-393606825769509/500000000000000), (-14456980137729/40000000000000)⟩⟩,
   [⟨⟨(53/168), (177/560)⟩, [strip265Cell0, strip265Cell1, strip265Cell2, strip265Cell4, strip265Cell6, strip265Cell7]⟩,
    ⟨⟨(177/560), (19/60)⟩, [strip265Cell0, strip265Cell1, strip265Cell3, strip265Cell5, strip265Cell6, strip265Cell7]⟩]⟩

theorem strip265Box0_checked : strip265Box0.check 15 = true := by decide +kernel

def strip265Box1 : CountCover :=
  ⟨⟨⟨(53/168), (19/60)⟩, ⟨(-82019/50000), (-3111/4000)⟩, (9101/50000), (44203/50000), (11759/25000), (14359/20000), (9101/50000), (13069/100000), (1799840092572890100872792456204630883202297378650103034119757/1481397907633159108915833165453842818297064140785225000000000), ⟨(4647052439/10000000000), (298775859/625000000)⟩, ⟨(-24505297179321/31250000000000), (-14456980137729/40000000000000)⟩⟩,
   [⟨⟨(53/168), (1061/3360)⟩, [strip265Cell8, strip265Cell9, strip265Cell10, strip265Cell12, strip265Cell13, strip265Cell21, strip265Cell23]⟩,
    ⟨⟨(1061/3360), (177/560)⟩, [strip265Cell8, strip265Cell9, strip265Cell10, strip265Cell12, strip265Cell14, strip265Cell15, strip265Cell21, strip265Cell23]⟩,
    ⟨⟨(177/560), (1063/3360)⟩, [strip265Cell8, strip265Cell9, strip265Cell11, strip265Cell16, strip265Cell17, strip265Cell18, strip265Cell22, strip265Cell23]⟩,
    ⟨⟨(1063/3360), (19/60)⟩, [strip265Cell8, strip265Cell9, strip265Cell11, strip265Cell16, strip265Cell19, strip265Cell20, strip265Cell22, strip265Cell23]⟩]⟩

theorem strip265Box1_checked : strip265Box1.check 15 = true := by decide +kernel

def strip265Box2 : CountCover :=
  ⟨⟨⟨(53/168), (19/60)⟩, ⟨(-4861/6250), (7949/20000)⟩, (11947/50000), (21163/25000), (26019/50000), (15329/20000), (11947/50000), (17367/100000), (554699246988322967895277020400830053749463393736192578234194092878771/457646081847270827671427100721123497417559225449087005710050000000000), ⟨(4647052439/10000000000), (963988013/2000000000)⟩, ⟨(-4685945731193/12500000000000), (7662740715337/40000000000000)⟩⟩,
   [⟨⟨(53/168), (177/560)⟩, [strip265Cell24, strip265Cell25, strip265Cell26, strip265Cell27, strip265Cell28, strip265Cell29, strip265Cell32]⟩,
    ⟨⟨(177/560), (59373445731193/187500000000000)⟩, [strip265Cell24, strip265Cell25, strip265Cell26, strip265Cell27, strip265Cell30, strip265Cell31, strip265Cell32]⟩,
    ⟨⟨(59373445731193/187500000000000), (19/60)⟩, [strip265Cell25, strip265Cell26, strip265Cell27, strip265Cell30, strip265Cell31, strip265Cell32]⟩]⟩

theorem strip265Box2_checked : strip265Box2.check 15 = true := by decide +kernel

def strip265Box3 : CountCover :=
  ⟨⟨⟨(53/168), (19/60)⟩, ⟨(1242/3125), (39033/25000)⟩, (19691/100000), (87411/100000), (24327/50000), (73463/100000), (19691/100000), (14161/100000), (14963649233440723897744433745360897294250455471169386196934069/12329217237946850609005149320542441799196101019043200000000000), ⟨(4647052439/10000000000), (4790785137/10000000000)⟩, ⟨(2885819564619/15625000000000), (186998716252521/250000000000000)⟩⟩,
   [⟨⟨(53/168), (19/60)⟩, [strip265Cell33, strip265Cell34, strip265Cell35]⟩]⟩

theorem strip265Box3_checked : strip265Box3.check 15 = true := by decide +kernel

def strip265Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip265Box0, strip265Box0_checked⟩,
   ⟨strip265Box1, strip265Box1_checked⟩,
   ⟨strip265Box2, strip265Box2_checked⟩,
   ⟨strip265Box3, strip265Box3_checked⟩]

end Sharp.Step15.CountPlacement
