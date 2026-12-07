module

public import Eighteen.CountPlacement.Strip220

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip220

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨5, (11/42), (21/80), (-21/32), (-5985891727/10000000000), (18667317697/10000000000), (-238281250000000000000/1166707355875714878759), 2⟩],
   [⟨5, (11/42), (21/80), (-5/8), (-5664314497/10000000000), (18667317697/10000000000), (-218750000000000000000/1166707355875714878759), 2⟩],
   (-1037385481898652683813060491114739397/1484869980692533589000000000000000000)⟩

theorem checked0 : input0.check 18 strip220Cell0 strip220Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨5, (21/80), (221/840), (-21/32), (-187304959/312500000), (9340463597/5000000000), (-5487500000000000000000/26153298066193943162049), 2⟩],
   [⟨5, (21/80), (221/840), (-5/8), (-1418262333/2500000000), (9340463597/5000000000), (-5050000000000000000000/26153298066193943162049), 2⟩],
   (-22277336583877055598330731778288759/30972733264163496781250000000000000)⟩

theorem checked1 : input1.check 18 strip220Cell1 strip220Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨5, (11/42), (221/840), (-5/8), (-5782871817/10000000000), (9340463597/5000000000), (-5050000000000000000000/26153298066193943162049), 2⟩],
   [⟨5, (11/42), (221/840), (-1/2), (-70147137/156250000), (9340463597/5000000000), (-1100000000000000000000/8717766022064647720683), 2⟩],
   (-2523056410271250000/5728380769128001303)⟩

theorem checked2 : input2.check 18 strip220Cell2 strip220Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨5, (11/42), (221/840), (-1/2), (-70147137/156250000), (9340463597/5000000000), (-1100000000000000000000/8717766022064647720683), 2⟩],
   [⟨5, (11/42), (221/840), (-3/8), (-636999779/2000000000), (9340463597/5000000000), (-1550000000000000000000/26153298066193943162049), 2⟩],
   (-96613668506250000/520761888102545573)⟩

theorem checked3 : input3.check 18 strip220Cell3 strip220Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(25/32),
   [(3/2)],
   [⟨5, (11/42), (21/80), (-3/8), (-3062741289/10000000000), (18667317697/10000000000), (-62500000000000000000/1166707355875714878759), 2⟩],
   [⟨5, (11/42), (21/80), (-5/16), (-481519781/2000000000), (18667317697/10000000000), (-7812500000000000000/388902451958571626253), 2⟩],
   (-916940650950000000/16333569787617869479)⟩

theorem checked4 : input4.check 18 strip220Cell4 strip220Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(25/32),
   [(3/2)],
   [⟨5, (21/80), (221/840), (-3/8), (-1538708239/5000000000), (9340463597/5000000000), (-1550000000000000000000/26153298066193943162049), 2⟩],
   [⟨5, (21/80), (221/840), (-5/16), (-121173199/500000000), (9340463597/5000000000), (-25000000000000000000/968640669118294191187), 2⟩],
   (-543992589300000000/6937892251172623279)⟩

theorem checked5 : input5.check 18 strip220Cell5 strip220Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (11/42), (21/80), (-5/16), (-481519781/2000000000), (18667317697/10000000000), (-7812500000000000000/388902451958571626253), 2⟩],
   [⟨5, (11/42), (21/80), (-1/4), (-1752015773/10000000000), (18667317697/10000000000), (3125000000000000000/233341471228230983453), 2⟩],
   (31417312500/374819594677)⟩

theorem checked6 : input6.check 18 strip220Cell6 strip220Box0.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (21/80), (221/840), (-5/16), (-121173199/500000000), (9340463597/5000000000), (-25000000000000000000/968640669118294191187), 2⟩],
   [⟨5, (21/80), (221/840), (-1/4), (-1768946611/10000000000), (9340463597/5000000000), (6250000000000000000/817290564754368891109), 2⟩],
   (19947500000/340719500079)⟩

theorem checked7 : input7.check 18 strip220Cell7 strip220Box0.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (11/42), (221/840), (-1/4), (-1875399799/10000000000), (9340463597/5000000000), (6250000000000000000/817290564754368891109), 2⟩],
   [⟨5, (11/42), (221/840), 0, (73470383/1000000000), (9340463597/5000000000), (115625000000000000000/817290564754368891109), 2⟩],
   (2190890597071231251/6814901721400000000)⟩

theorem checked8 : input8.check 18 strip220Cell8 strip220Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip220Box0.domain 18)
  | 0 => some ⟨strip220Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip220Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip220Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip220Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip220Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip220Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip220Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip220Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip220Cell8, input8.certify checked8⟩
  | _ => none

theorem covers0 : strip220Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip220
