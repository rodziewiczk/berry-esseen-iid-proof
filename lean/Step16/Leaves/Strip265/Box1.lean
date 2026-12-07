module

public import Step16.CountPlacement.Strip265

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip265

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(55/64),
   [(5/4)],
   [⟨5, (53/168), (19/60), (-1/2), (-4867053919/10000000000), (372140953/200000000), (-531250000/1744410717), 2⟩],
   [⟨5, (53/168), (19/60), (-1/4), (-2398873997/10000000000), (372140953/200000000), (-296875000/1744410717), 2⟩],
   (-11175542292431007613176635459124419391/20987013767031811401875000000000000000)⟩

theorem checked2 : input2.check 16 strip265Cell2 strip265Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (53/168), (19/60), (-1/4), (-2398873997/10000000000), (372140953/200000000), (-296875000/1744410717), 2⟩],
   [⟨5, (53/168), (19/60), 0, (25253321/2000000000), (372140953/200000000), (-62500000/1744410717), 2⟩],
   (-2875506062040000000/33579222027250898243)⟩

theorem checked3 : input3.check 16 strip265Cell3 strip265Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (53/168), (19/60), 0, (25253321/2000000000), (372140953/200000000), (-62500000/1744410717), 2⟩],
   [⟨5, (53/168), (19/60), (1/16), (761047461/10000000000), (372140953/200000000), (-3906250/1744410717), 2⟩],
   (167559000000/5664756923141)⟩

theorem checked4 : input4.check 16 strip265Cell4 strip265Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (53/168), (177/560), (1/16), (432690473/5000000000), (1859764633/1000000000), (125000000000000000000/43394508108010848627027), 2⟩],
   [⟨5, (53/168), (177/560), (1/8), (1500474673/10000000000), (1859764633/1000000000), (4750000000000000000000/130183524324032545881081), 2⟩],
   (871306800000/5664756923141)⟩

theorem checked5 : input5.check 16 strip265Cell5 strip265Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (177/560), (19/60), (1/16), (85685819/1000000000), (372140953/200000000), (-3906250/1744410717), 2⟩],
   [⟨5, (177/560), (19/60), (1/8), (372944601/2500000000), (372140953/200000000), (1750000000000000000000/55821142956013955285739), 2⟩],
   (21224140000000/157594130277681)⟩

theorem checked6 : input6.check 16 strip265Cell6 strip265Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (53/168), (177/560), (1/8), (1500474673/10000000000), (1859764633/1000000000), (4750000000000000000000/130183524324032545881081), 2⟩],
   [⟨5, (53/168), (177/560), (3/16), (10673951/50000000), (1859764633/1000000000), (9125000000000000000000/130183524324032545881081), 2⟩],
   (1575054600000/5664756923141)⟩

theorem checked7 : input7.check 16 strip265Cell7 strip265Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (177/560), (19/60), (1/8), (372944601/2500000000), (372140953/200000000), (1750000000000000000000/55821142956013955285739), 2⟩],
   [⟨5, (177/560), (19/60), (3/16), (53150761/250000000), (372140953/200000000), (3625000000000000000000/55821142956013955285739), 2⟩],
   (40772690000000/157594130277681)⟩

theorem checked8 : input8.check 16 strip265Cell8 strip265Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(43/64),
   [(5/4)],
   [⟨6, (53/168), (19/60), (-13/16), (-7597383811/10000000000), (372140953/200000000), (3625000000000000000000/55821142956013955285739), 2⟩],
   [⟨6, (53/168), (19/60), (-3/4), (-6848468851/10000000000), (372140953/200000000), (5500000000000000000000/55821142956013955285739), 2⟩],
   (153241875376276862259/442559134620390625000)⟩

theorem checked9 : input9.check 16 strip265Cell9 strip265Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip265Box1.domain 16)
  | 2 => some ⟨strip265Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip265Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip265Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip265Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip265Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip265Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip265Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip265Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip265Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip265
