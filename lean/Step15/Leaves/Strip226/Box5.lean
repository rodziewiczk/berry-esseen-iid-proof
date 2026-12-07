module

public import Step15.CountPlacement.Strip226

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip226

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input54 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (113/420), (181/672), (-51/64), (-6738142723/10000000000), (4295328649/2500000000), (356445312500000000000/3758412567804489432999), 2⟩],
   [⟨5, (113/420), (181/672), (-25/32), (-1308457481/2000000000), (4295328649/2500000000), (390625000000000000000/3758412567804489432999), 2⟩],
   (21468496875000/51280787197153)⟩

theorem checked54 : input54.check 15 strip226Cell54 strip226Box5.domain := by decide +kernel

def input55 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (181/672), (151/560), (-51/64), (-3375260667/5000000000), (137498423/80000000), (8666992187500000000/93993062596120200429), 2⟩],
   [⟨5, (181/672), (151/560), (-25/32), (-6554968533/10000000000), (137498423/80000000), (3173828125000000000/31331020865373400143), 2⟩],
   (22440937500/55001284319)⟩

theorem checked55 : input55.check 15 strip226Cell55 strip226Box5.domain := by decide +kernel

def input56 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (113/420), (151/560), (-25/32), (-3302635167/5000000000), (137498423/80000000), (3173828125000000000/31331020865373400143), 2⟩],
   [⟨5, (113/420), (151/560), (-3/4), (-1553537969/2500000000), (137498423/80000000), (11230468750000000000/93993062596120200429), 2⟩],
   (25133850000000/51280787197153)⟩

theorem checked56 : input56.check 15 strip226Cell56 strip226Box5.domain := by decide +kernel

def input57 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (151/560), (675220718776609/2500000000000000), (-51/64), (-6793932263/10000000000), (17196246879/10000000000), (11859428698464531250/134345678742937402947), 2⟩],
   [⟨5, (151/560), (675220718776609/2500000000000000), (-25/32), (-3299345543/5000000000), (17196246879/10000000000), (4360043941154843750/44781892914312467649), 2⟩],
   (15559050000000/39152934318703)⟩

theorem checked57 : input57.check 15 strip226Cell57 strip226Box5.domain := by decide +kernel

def input58 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (151/560), (227/840), (-25/32), (-6630257683/10000000000), (4299812501/2500000000), (45166015625000000000/470291992348132791081), 2⟩],
   [⟨5, (151/560), (227/840), (-3/4), (-6240322639/10000000000), (4299812501/2500000000), (53710937500000000000/470291992348132791081), 2⟩],
   (18351700000000/39152934318703)⟩

theorem checked58 : input58.check 15 strip226Cell58 strip226Box5.domain := by decide +kernel

def input59 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (113/420), (227/840), (-3/4), (-3170025081/5000000000), (4299812501/2500000000), (53710937500000000000/470291992348132791081), 2⟩],
   [⟨5, (113/420), (227/840), (-1/2), (-203200523/625000000), (4299812501/2500000000), (122070312500000000000/470291992348132791081), 3⟩],
   (54456675000000/51280787197153)⟩

theorem checked59 : input59.check 15 strip226Cell59 strip226Box5.domain := by decide +kernel

def input60 : CountLeafInput :=
  ⟨(5/8),
   [(3/2)],
   [⟨5, (113/420), (227/840), (-1/2), (-203200523/625000000), (4299812501/2500000000), (122070312500000000000/470291992348132791081), 3⟩],
   [⟨5, (113/420), (227/840), 0, (628459721/2500000000), (4299812501/2500000000), (258789062500000000000/470291992348132791081), 4⟩],
   (84689645840815691907/51280787197153000000)⟩

theorem checked60 : input60.check 15 strip226Cell60 strip226Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip226Box5.domain 15)
  | 54 => some ⟨strip226Cell54, input54.certify checked54⟩
  | 55 => some ⟨strip226Cell55, input55.certify checked55⟩
  | 56 => some ⟨strip226Cell56, input56.certify checked56⟩
  | 57 => some ⟨strip226Cell57, input57.certify checked57⟩
  | 58 => some ⟨strip226Cell58, input58.certify checked58⟩
  | 59 => some ⟨strip226Cell59, input59.certify checked59⟩
  | 60 => some ⟨strip226Cell60, input60.certify checked60⟩
  | _ => none

theorem covers5 : strip226Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step15.Leaves.Strip226
