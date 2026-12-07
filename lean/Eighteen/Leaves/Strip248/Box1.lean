module

public import Eighteen.CountPlacement.Strip248

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip248

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (31/105), (83/280), (-1/2), (-4722310007/10000000000), (4843846691/2500000000), (-812500000000000000000/1883718157482225472359), 3⟩],
   [⟨5, (31/105), (83/280), 0, (55180789/5000000000), (4843846691/2500000000), (-2937500000000000000000/16953463417340029251231), 2⟩],
   (-5393661577998209643309958607513780637/8882416785739026256000000000000000000)⟩

theorem checked4 : input4.check 18 strip248Cell4 strip248Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (31/105), (83/280), 0, (55180789/5000000000), (4843846691/2500000000), (-2937500000000000000000/16953463417340029251231), 2⟩],
   [⟨5, (31/105), (83/280), (1/8), (1363171561/10000000000), (4843846691/2500000000), (-1843750000000000000000/16953463417340029251231), 2⟩],
   (-7524425619555468750/20540588817021498217)⟩

theorem checked5 : input5.check 18 strip248Cell5 strip248Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (31/105), (71/240), (1/8), (739222811/5000000000), (19364109843/10000000000), (-100000000000000000000/968205492034925979537), 2⟩],
   [⟨5, (31/105), (71/240), (3/16), (131822419/625000000), (19364109843/10000000000), (-68750000000000000000/968205492034925979537), 2⟩],
   (-3635436121593750000/14647311877011890321)⟩

theorem checked6 : input6.check 18 strip248Cell6 strip248Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (71/240), (83/280), (1/8), (184289007/1250000000), (4843846691/2500000000), (-1843750000000000000000/16953463417340029251231), 2⟩],
   [⟨5, (71/240), (83/280), (3/16), (16444717/78125000), (4843846691/2500000000), (-1296875000000000000000/16953463417340029251231), 2⟩],
   (-57709194295500000000/214879272201779387189)⟩

theorem checked7 : input7.check 18 strip248Cell7 strip248Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨6, (31/105), (83/280), (-13/16), (-7804009883/10000000000), (4843846691/2500000000), (-1296875000000000000000/16953463417340029251231), 2⟩],
   [⟨6, (31/105), (83/280), (-3/4), (-1777040371/2500000000), (4843846691/2500000000), (-250000000000000000000/5651154472446676417077), 2⟩],
   (-10347573952923046875/82162355268085992868)⟩

theorem checked8 : input8.check 18 strip248Cell8 strip248Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(59/64),
   [0],
   [⟨5, (31/105), (83/280), (1/4), (1312399687/5000000000), (4843846691/2500000000), (-250000000000000000000/5651154472446676417077), 2⟩],
   [⟨5, (31/105), (83/280), (1/2), (1030722177/2000000000), (4843846691/2500000000), (143750000000000000000/1695346342105633582211), 2⟩],
   (26654459996185445277/83712595660096000000)⟩

theorem checked9 : input9.check 18 strip248Cell9 strip248Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip248Box1.domain 18)
  | 4 => some ⟨strip248Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip248Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip248Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip248Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip248Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip248Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip248Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip248
