module

public import Seventeen.CountPlacement.Strip252

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip252

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (3/10), (253/840), (-1/2), (-4802874729/10000000000), (3783158017/2000000000), (-130250000000000000000000/397231591757095314620247), 2⟩],
   [⟨5, (3/10), (253/840), 0, (156778147/10000000000), (3783158017/2000000000), (-25250000000000000000000/397231591757095314620247), 2⟩],
   (-183607481533963191184423631934406377/974689432617314228125000000000000000)⟩

theorem checked2 : input2.check 17 strip252Cell2 strip252Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (3/10), (253/840), 0, (156778147/10000000000), (3783158017/2000000000), (-25250000000000000000000/397231591757095314620247), 2⟩],
   [⟨5, (3/10), (253/840), (1/8), (35565633/250000000), (3783158017/2000000000), (125000000000000000000/49653948980472109446327), 2⟩],
   (2493437500/48117044787)⟩

theorem checked3 : input3.check 17 strip252Cell3 strip252Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (3/10), (253/840), (1/8), (35565633/250000000), (3783158017/2000000000), (125000000000000000000/49653948980472109446327), 2⟩],
   [⟨5, (3/10), (253/840), (3/16), (16446523/80000000), (3783158017/2000000000), (1765625000000000000000/49653948980472109446327), 2⟩],
   (1246718750/6873863541)⟩

theorem checked4 : input4.check 17 strip252Cell4 strip252Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨6, (3/10), (253/840), (-13/16), (-7601548729/10000000000), (3783158017/2000000000), (1765625000000000000000/49653948980472109446327), 2⟩],
   [⟨6, (3/10), (253/840), (-3/4), (-686369433/1000000000), (3783158017/2000000000), (3406250000000000000000/49653948980472109446327), 2⟩],
   (4986875000/16039014929)⟩

theorem checked5 : input5.check 17 strip252Cell5 strip252Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨6, (3/10), (253/840), (-3/4), (-686369433/1000000000), (3783158017/2000000000), (3406250000000000000000/49653948980472109446327), 2⟩],
   [⟨6, (3/10), (253/840), (-1/2), (-3936913761/10000000000), (3783158017/2000000000), (906250000000000000000/4513995361861100858757), 3⟩],
   (1328373611730322849/3849363582960000000)⟩

theorem checked6 : input6.check 17 strip252Cell6 strip252Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip252Box1.domain 17)
  | 2 => some ⟨strip252Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip252Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip252Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip252Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip252Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip252Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip252
