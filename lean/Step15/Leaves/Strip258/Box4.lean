module

public import Step15.CountPlacement.Strip258

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip258

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input28 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (43/140), (288768766156289/937500000000000), (-25/32), (-1883922821/2500000000), (2235073857/1250000000), (-2007751292503120000000/8940295425980358629071), 2⟩],
   [⟨5, (43/140), (288768766156289/937500000000000), (-3/4), (-7210182427/10000000000), (2235073857/1250000000), (-1851501292503120000000/8940295425980358629071), 2⟩],
   (-17888368786371673595414360280465027750000000/27673270303732016223348396292996344607683409)⟩

theorem checked28 : input28.check 15 strip258Cell28 strip258Box4.domain := by decide +kernel

def input29 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (43/140), (37/120), (-3/4), (-7262513919/10000000000), (17885632037/10000000000), (-1875000000000000000000/8942816017763836991569), 2⟩],
   [⟨5, (43/140), (37/120), (-1/2), (-2312902161/5000000000), (17885632037/10000000000), (-625000000000000000000/8942816017763836991569), 2⟩],
   (-7950386127276299375739715680206679/41030068703921279855468750000000000)⟩

theorem checked29 : input29.check 15 strip258Cell29 strip258Box4.domain := by decide +kernel

def input30 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (43/140), (37/120), (-1/2), (-2312902161/5000000000), (17885632037/10000000000), (-625000000000000000000/8942816017763836991569), 2⟩],
   [⟨5, (43/140), (37/120), (-1/4), (-1963253317/10000000000), (17885632037/10000000000), (7812500000000000000/111785200246282971123), 2⟩],
   (5585300000000/19241204216887)⟩

theorem checked30 : input30.check 15 strip258Cell30 strip258Box4.domain := by decide +kernel

def input31 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (43/140), (37/120), (-1/4), (-1963253317/10000000000), (17885632037/10000000000), (7812500000000000000/111785200246282971123), 2⟩],
   [⟨5, (43/140), (37/120), 0, (336006473/5000000000), (17885632037/10000000000), (7812500000000000000/37261733415427657041), 3⟩],
   (14796719928375091371/38482408433774000000)⟩

theorem checked31 : input31.check 15 strip258Cell31 strip258Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip258Box4.domain 15)
  | 28 => some ⟨strip258Cell28, input28.certify checked28⟩
  | 29 => some ⟨strip258Cell29, input29.certify checked29⟩
  | 30 => some ⟨strip258Cell30, input30.certify checked30⟩
  | 31 => some ⟨strip258Cell31, input31.certify checked31⟩
  | _ => none

theorem covers4 : strip258Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step15.Leaves.Strip258
