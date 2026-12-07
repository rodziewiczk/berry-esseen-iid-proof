module

public import Step15.CountPlacement.Strip226

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip226

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input61 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (113/420), (181/672), (-51/64), (-6738142723/10000000000), (4295328649/2500000000), (356445312500000000000/3758412567804489432999), 2⟩],
   [⟨5, (113/420), (181/672), (-25/32), (-1308457481/2000000000), (4295328649/2500000000), (390625000000000000000/3758412567804489432999), 2⟩],
   (21468496875000/51280787197153)⟩

theorem checked61 : input61.check 15 strip226Cell61 strip226Box6.domain := by decide +kernel

def input62 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (181/672), (151/560), (-51/64), (-3375260667/5000000000), (137498423/80000000), (8666992187500000000/93993062596120200429), 2⟩],
   [⟨5, (181/672), (151/560), (-25/32), (-6554968533/10000000000), (137498423/80000000), (3173828125000000000/31331020865373400143), 2⟩],
   (22440937500/55001284319)⟩

theorem checked62 : input62.check 15 strip226Cell62 strip226Box6.domain := by decide +kernel

def input63 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (113/420), (151/560), (-25/32), (-3302635167/5000000000), (137498423/80000000), (3173828125000000000/31331020865373400143), 2⟩],
   [⟨5, (113/420), (151/560), (-3/4), (-1553537969/2500000000), (137498423/80000000), (11230468750000000000/93993062596120200429), 2⟩],
   (25133850000000/51280787197153)⟩

theorem checked63 : input63.check 15 strip226Cell63 strip226Box6.domain := by decide +kernel

def input64 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (151/560), (675220718776609/2500000000000000), (-51/64), (-6793932263/10000000000), (17196246879/10000000000), (11859428698464531250/134345678742937402947), 2⟩],
   [⟨5, (151/560), (675220718776609/2500000000000000), (-25/32), (-3299345543/5000000000), (17196246879/10000000000), (4360043941154843750/44781892914312467649), 2⟩],
   (15559050000000/39152934318703)⟩

theorem checked64 : input64.check 15 strip226Cell64 strip226Box6.domain := by decide +kernel

def input65 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (151/560), (227/840), (-25/32), (-6630257683/10000000000), (4299812501/2500000000), (45166015625000000000/470291992348132791081), 2⟩],
   [⟨5, (151/560), (227/840), (-3/4), (-6240322639/10000000000), (4299812501/2500000000), (53710937500000000000/470291992348132791081), 2⟩],
   (18351700000000/39152934318703)⟩

theorem checked65 : input65.check 15 strip226Cell65 strip226Box6.domain := by decide +kernel

def input66 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (113/420), (227/840), (-3/4), (-3170025081/5000000000), (4299812501/2500000000), (53710937500000000000/470291992348132791081), 2⟩],
   [⟨5, (113/420), (227/840), (-1/2), (-203200523/625000000), (4299812501/2500000000), (122070312500000000000/470291992348132791081), 3⟩],
   (54456675000000/51280787197153)⟩

theorem checked66 : input66.check 15 strip226Cell66 strip226Box6.domain := by decide +kernel

def input67 : CountLeafInput :=
  ⟨(5/8),
   [(3/2)],
   [⟨5, (113/420), (227/840), (-1/2), (-203200523/625000000), (4299812501/2500000000), (122070312500000000000/470291992348132791081), 3⟩],
   [⟨5, (113/420), (227/840), 0, (628459721/2500000000), (4299812501/2500000000), (258789062500000000000/470291992348132791081), 4⟩],
   (10590964954915520511/6410098399644125000)⟩

theorem checked67 : input67.check 15 strip226Cell67 strip226Box6.domain := by decide +kernel

def lookup6 : ℕ → Option (CertifiedRectangle strip226Box6.domain 15)
  | 61 => some ⟨strip226Cell61, input61.certify checked61⟩
  | 62 => some ⟨strip226Cell62, input62.certify checked62⟩
  | 63 => some ⟨strip226Cell63, input63.certify checked63⟩
  | 64 => some ⟨strip226Cell64, input64.certify checked64⟩
  | 65 => some ⟨strip226Cell65, input65.certify checked65⟩
  | 66 => some ⟨strip226Cell66, input66.certify checked66⟩
  | 67 => some ⟨strip226Cell67, input67.certify checked67⟩
  | _ => none

theorem covers6 : strip226Box6.checkLeaves lookup6 := by decide +kernel

end Sharp.Step15.Leaves.Strip226
