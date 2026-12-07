module

public import Step15.CountPlacement.Strip258

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip258

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input35 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (43/140), (1033/3360), (-7/32), (-737506327/5000000000), (3574248143/2000000000), (371093750000000000000/3909333906392213990313), 2⟩],
   [⟨5, (43/140), (1033/3360), (-3/16), (-1143445281/10000000000), (3574248143/2000000000), (48828125000000000000/434370434043579332257), 2⟩],
   (8028868750000/19241204216887)⟩

theorem checked35 : input35.check 15 strip258Cell35 strip258Box6.domain := by decide +kernel

def input36 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (1033/3360), (517/1680), (-7/32), (-4635349/31250000), (8938023271/5000000000), (361328125000000000000/3910385181729864915693), 2⟩],
   [⟨5, (1033/3360), (517/1680), (-3/16), (-71995547/625000000), (8938023271/5000000000), (39062500000000000000/355489561975442265063), 2⟩],
   (452409300000000/1109189576612741)⟩

theorem checked36 : input36.check 15 strip258Cell36 strip258Box6.domain := by decide +kernel

def input37 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (517/1680), (69/224), (-7/32), (-1491544577/10000000000), (17880843647/10000000000), (19531250000000000000/217301919349548878243), 2⟩],
   [⟨5, (517/1680), (69/224), (-3/16), (-290086451/2500000000), (17880843647/10000000000), (209960937500000000000/1955717274145939904187), 2⟩],
   (1436220000000/3604170932851)⟩

theorem checked37 : input37.check 15 strip258Cell37 strip258Box6.domain := by decide +kernel

def input38 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (69/224), (37/120), (-7/32), (-1499711639/10000000000), (17885632037/10000000000), (9765625000000000000/111785200246282971123), 2⟩],
   [⟨5, (69/224), (37/120), (-3/16), (-1168696719/10000000000), (17885632037/10000000000), (3906250000000000000/37261733415427657041), 2⟩],
   (3842686400000/9875365096803)⟩

theorem checked38 : input38.check 15 strip258Cell38 strip258Box6.domain := by decide +kernel

def input39 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (43/140), (517/1680), (-3/16), (-382571/3200000), (8938023271/5000000000), (39062500000000000000/355489561975442265063), 2⟩],
   [⟨5, (43/140), (517/1680), (-1/8), (-534414993/10000000000), (8938023271/5000000000), (566406250000000000000/3910385181729864915693), 2⟩],
   (10472437500000/19241204216887)⟩

theorem checked39 : input39.check 15 strip258Cell39 strip258Box6.domain := by decide +kernel

def input40 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (517/1680), (37/120), (-3/16), (-606166457/5000000000), (17885632037/10000000000), (3906250000000000000/37261733415427657041), 2⟩],
   [⟨5, (517/1680), (37/120), (-1/8), (-55186783/1000000000), (17885632037/10000000000), (15625000000000000000/111785200246282971123), 2⟩],
   (20825190000000/39645880261361)⟩

theorem checked40 : input40.check 15 strip258Cell40 strip258Box6.domain := by decide +kernel

def input41 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (43/140), (37/120), (-1/8), (-127692363/2000000000), (17885632037/10000000000), (15625000000000000000/111785200246282971123), 2⟩],
   [⟨5, (43/140), (37/120), 0, (336006473/5000000000), (17885632037/10000000000), (7812500000000000000/37261733415427657041), 3⟩],
   (15359575000000/19241204216887)⟩

theorem checked41 : input41.check 15 strip258Cell41 strip258Box6.domain := by decide +kernel

def input42 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (43/140), (37/120), 0, (336006473/5000000000), (17885632037/10000000000), (7812500000000000000/37261733415427657041), 3⟩],
   [⟨5, (43/140), (37/120), (1/4), (161360273/500000000), (17885632037/10000000000), (39062500000000000000/111785200246282971123), 3⟩],
   (25133850000000/19241204216887)⟩

theorem checked42 : input42.check 15 strip258Cell42 strip258Box6.domain := by decide +kernel

def input43 : CountLeafInput :=
  ⟨(37/64),
   [(3/2)],
   [⟨6, (43/140), (37/120), (-3/4), (-5490853/9765625), (17885632037/10000000000), (39062500000000000000/111785200246282971123), 3⟩],
   [⟨6, (43/140), (37/120), (-1/2), (-1160869099/5000000000), (17885632037/10000000000), (54687500000000000000/111785200246282971123), 3⟩],
   (59045040853274189567/38482408433774000000)⟩

theorem checked43 : input43.check 15 strip258Cell43 strip258Box6.domain := by decide +kernel

def lookup6 : ℕ → Option (CertifiedRectangle strip258Box6.domain 15)
  | 35 => some ⟨strip258Cell35, input35.certify checked35⟩
  | 36 => some ⟨strip258Cell36, input36.certify checked36⟩
  | 37 => some ⟨strip258Cell37, input37.certify checked37⟩
  | 38 => some ⟨strip258Cell38, input38.certify checked38⟩
  | 39 => some ⟨strip258Cell39, input39.certify checked39⟩
  | 40 => some ⟨strip258Cell40, input40.certify checked40⟩
  | 41 => some ⟨strip258Cell41, input41.certify checked41⟩
  | 42 => some ⟨strip258Cell42, input42.certify checked42⟩
  | 43 => some ⟨strip258Cell43, input43.certify checked43⟩
  | _ => none

theorem covers6 : strip258Box6.checkLeaves lookup6 := by decide +kernel

end Sharp.Step15.Leaves.Strip258
