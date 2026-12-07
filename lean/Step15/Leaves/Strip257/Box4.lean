module

public import Step15.CountPlacement.Strip257

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip257

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input23 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (257/840), (103/336), (-13/16), (-3902398637/5000000000), (1785677083/1000000000), (-14375000000000000000000/62498697894481124364249), 2⟩],
   [⟨5, (257/840), (103/336), (-3/4), (-286040017/400000000), (1785677083/1000000000), (-4062500000000000000000/20832899298160374788083), 2⟩],
   (-3418880896002877701117472592326393587/5509746373910886091176757812500000000)⟩

theorem checked23 : input23.check 15 strip257Cell23 strip257Box4.domain := by decide +kernel

def input24 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (103/336), (43/140), (-13/16), (-78091487/100000000), (17866426159/10000000000), (-29375000000000000000000/125064983085782489968253), 2⟩],
   [⟨5, (103/336), (43/140), (-3/4), (-3578566507/5000000000), (17866426159/10000000000), (-25000000000000000000000/125064983085782489968253), 2⟩],
   (-334547251801093735001143937595812907/526113187444377995117187500000000000)⟩

theorem checked24 : input24.check 15 strip257Cell24 strip257Box4.domain := by decide +kernel

def input25 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (257/840), (43/140), (-3/4), (-1812783199/2500000000), (17866426159/10000000000), (-25000000000000000000000/125064983085782489968253), 2⟩],
   [⟨5, (257/840), (43/140), (-1/2), (-4602138691/10000000000), (17866426159/10000000000), (-7500000000000000000000/125064983085782489968253), 2⟩],
   (-549157116937500000/3363470917441980323)⟩

theorem checked25 : input25.check 15 strip257Cell25 strip257Box4.domain := by decide +kernel

def input26 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (257/840), (43/140), (-1/2), (-4602138691/10000000000), (17866426159/10000000000), (-7500000000000000000000/125064983085782489968253), 2⟩],
   [⟨5, (257/840), (43/140), 0, (709150393/10000000000), (17866426159/10000000000), (429687500000000000000/1954140361139463516117), 3⟩],
   (8849740317828932697/23014522902121300000)⟩

theorem checked26 : input26.check 15 strip257Cell26 strip257Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip257Box4.domain 15)
  | 23 => some ⟨strip257Cell23, input23.certify checked23⟩
  | 24 => some ⟨strip257Cell24, input24.certify checked24⟩
  | 25 => some ⟨strip257Cell25, input25.certify checked25⟩
  | 26 => some ⟨strip257Cell26, input26.certify checked26⟩
  | _ => none

theorem covers4 : strip257Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step15.Leaves.Strip257
