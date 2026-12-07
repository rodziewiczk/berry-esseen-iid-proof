module

public import Seventeen.CountPlacement.Strip276

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip276

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input64 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨6, (23/70), (79/240), (-25/32), (-7617964207/10000000000), (3874982079/2000000000), (-5656250000000000000000/29062365588325214479851), 2⟩],
   [⟨6, (23/70), (79/240), (-3/4), (-7293175411/10000000000), (3874982079/2000000000), (-5187500000000000000000/29062365588325214479851), 2⟩],
   (-2593585468357692850907165750606143173/4392823159359163358200000000000000000)⟩

theorem checked64 : input64.check 17 strip276Cell64 strip276Box1.domain := by decide +kernel

def input65 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨6, (79/240), (277/840), (-25/32), (-3811118991/5000000000), (19383815017/10000000000), (-8131250000000000000000/40706011529314293079533), 2⟩],
   [⟨6, (79/240), (277/840), (-3/4), (-7298271227/10000000000), (19383815017/10000000000), (-7475000000000000000000/40706011529314293079533), 2⟩],
   (-13192033935972000405630291263284278573/21718090004947901242450000000000000000)⟩

theorem checked65 : input65.check 17 strip276Cell65 strip276Box1.domain := by decide +kernel

def input66 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨6, (23/70), (277/840), (-3/4), (-1850986341/2500000000), (19383815017/10000000000), (-7475000000000000000000/40706011529314293079533), 2⟩],
   [⟨6, (23/70), (277/840), (-1/2), (-4781693107/10000000000), (19383815017/10000000000), (-25000000000000000000/457370916059711158197), 2⟩],
   (-1692191278125000000/11235555643726487159)⟩

theorem checked66 : input66.check 17 strip276Cell66 strip276Box1.domain := by decide +kernel

def input67 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (23/70), (277/840), (-1/2), (-4781693107/10000000000), (19383815017/10000000000), (-25000000000000000000/457370916059711158197), 2⟩],
   [⟨6, (23/70), (277/840), 0, (236837361/5000000000), (19383815017/10000000000), (41375000000000000000000/203530057689913437756399), 2⟩],
   (172831753051683341/518100993565000000)⟩

theorem checked67 : input67.check 17 strip276Cell67 strip276Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip276Box1.domain 17)
  | 64 => some ⟨strip276Cell64, input64.certify checked64⟩
  | 65 => some ⟨strip276Cell65, input65.certify checked65⟩
  | 66 => some ⟨strip276Cell66, input66.certify checked66⟩
  | 67 => some ⟨strip276Cell67, input67.certify checked67⟩
  | _ => none

theorem covers1 : strip276Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip276
