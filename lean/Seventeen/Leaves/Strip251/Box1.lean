module

public import Seventeen.CountPlacement.Strip251

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip251

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (251/840), (3/10), (-1/2), (-4798989731/10000000000), (4723610907/2500000000), (-3000000000000000000000/9447221811873563976599), 2⟩],
   [⟨5, (251/840), (3/10), 0, (3460343/200000000), (4723610907/2500000000), (-500000000000000000000/9447221811873563976599), 2⟩],
   (-3436536625680115867215011429588068637/22852839160358013228187500000000000000)⟩

theorem checked2 : input2.check 17 strip251Cell2 strip251Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (251/840), (3/10), 0, (3460343/200000000), (4723610907/2500000000), (-500000000000000000000/9447221811873563976599), 2⟩],
   [⟨5, (251/840), (3/10), (1/8), (719994091/5000000000), (4723610907/2500000000), (25000000000000000000/1889444362787481615451), 2⟩],
   (3351180000000/35616450617381)⟩

theorem checked3 : input3.check 17 strip251Cell3 strip251Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (251/840), (3/10), (1/8), (719994091/5000000000), (4723610907/2500000000), (25000000000000000000/1889444362787481615451), 2⟩],
   [⟨5, (251/840), (3/10), (3/16), (414680871/2000000000), (4723610907/2500000000), (12500000000000000000/269920623255354516493), 2⟩],
   (151640895000000/676712561730239)⟩

theorem checked4 : input4.check 17 strip251Cell4 strip251Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨6, (251/840), (3/10), (-13/16), (-7567260627/10000000000), (4723610907/2500000000), (12500000000000000000/269920623255354516493), 2⟩],
   [⟨6, (251/840), (3/10), (-3/4), (-3412603313/5000000000), (4723610907/2500000000), (150000000000000000000/1889444362787481615451), 2⟩],
   (117128874752769886713/338356280865119500000)⟩

theorem checked5 : input5.check 17 strip251Cell5 strip251Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨6, (1016712826739133/3400000000000000), (3/10), (-3/4), (-1356689031/2000000000), (4723610907/2500000000), (150000000000000000000/1889444362787481615451), 2⟩],
   [⟨6, (1016712826739133/3400000000000000), (3/10), (-1/2), (-1922771343/5000000000), (4723610907/2500000000), (400000000000000000000/1889444362787481615451), 3⟩],
   (319824686352517925737500000000000000000/924489225881444395376404506154984490311)⟩

theorem checked6 : input6.check 17 strip251Cell6 strip251Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip251Box1.domain 17)
  | 2 => some ⟨strip251Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip251Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip251Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip251Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip251Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip251Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip251
