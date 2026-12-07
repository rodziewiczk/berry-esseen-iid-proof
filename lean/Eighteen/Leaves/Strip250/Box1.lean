module

public import Eighteen.CountPlacement.Strip250

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip250

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (25/84), (251/840), 0, (48984851/5000000000), (1942010057/1000000000), (-26500000000000000000000/135940703976411361422633), 2⟩],
   [⟨5, (25/84), (251/840), (1/8), (1348560077/10000000000), (1942010057/1000000000), (-17750000000000000000000/135940703976411361422633), 2⟩],
   (-236979135889048247312242170095021360343/530896008576649034000000000000000000000)⟩

theorem checked6 : input6.check 18 strip250Cell6 strip250Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (25/84), (167/560), (1/8), (1463381977/10000000000), (2426122633/1250000000), (-4250000000000000000000/33965716856365665945441), 2⟩],
   [⟨5, (25/84), (167/560), (3/16), (2093699199/10000000000), (2426122633/1250000000), (-3156250000000000000000/33965716856365665945441), 2⟩],
   (-1397676460118400000/4240171008316252151)⟩

theorem checked7 : input7.check 18 strip250Cell7 strip250Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (167/560), (251/840), (1/8), (1460225309/10000000000), (1942010057/1000000000), (-17750000000000000000000/135940703976411361422633), 2⟩],
   [⟨5, (167/560), (251/840), (3/16), (209044761/1000000000), (1942010057/1000000000), (-13375000000000000000000/135940703976411361422633), 2⟩],
   (-34412403660425000000/98427220166367380651)⟩

theorem checked8 : input8.check 18 strip250Cell8 strip250Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨6, (25/84), (251/840), (-13/16), (-3922678569/5000000000), (1942010057/1000000000), (-13375000000000000000000/135940703976411361422633), 2⟩],
   [⟨6, (25/84), (251/840), (-3/4), (-178935819/250000000), (1942010057/1000000000), (-1000000000000000000000/15104522664045706824737), 2⟩],
   (-55337483403956250/265448004288324517)⟩

theorem checked9 : input9.check 18 strip250Cell9 strip250Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(15/16),
   [0],
   [⟨5, (25/84), (251/840), (1/4), (1304850781/5000000000), (1942010057/1000000000), (-1000000000000000000000/15104522664045706824737), 2⟩],
   [⟨5, (25/84), (251/840), (1/2), (5142902057/10000000000), (1942010057/1000000000), (53125000000000000000/849629400038386798523), 2⟩],
   (2872440000/9634090117)⟩

theorem checked10 : input10.check 18 strip250Cell10 strip250Box1.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨6, (25/84), (251/840), (-1/2), (-1099548209/2500000000), (1942010057/1000000000), (53125000000000000000/849629400038386798523), 2⟩],
   [⟨6, (25/84), (251/840), 0, (251500873/2500000000), (1942010057/1000000000), (271875000000000000000/849629400038386798523), 3⟩],
   (76644739471508204787/240852252925000000000)⟩

theorem checked11 : input11.check 18 strip250Cell11 strip250Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip250Box1.domain 18)
  | 6 => some ⟨strip250Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip250Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip250Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip250Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip250Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip250Cell11, input11.certify checked11⟩
  | _ => none

theorem covers1 : strip250Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip250
