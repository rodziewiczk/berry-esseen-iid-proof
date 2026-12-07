module

public import Step16.CountPlacement.Strip222

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip222

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (37/140), (223/840), (-1/4), (-535837567/2500000000), (3532691509/2000000000), (-13062500000/46366576053), 2⟩],
   [⟨4, (37/140), (223/840), 0, (165427747/5000000000), (3532691509/2000000000), (-6500000000/46366576053), 2⟩],
   (-71626805328471106289480538002886573/152710841838026357734375000000000000)⟩

theorem checked4 : input4.check 16 strip222Cell4 strip222Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (37/140), (223/840), 0, (165427747/5000000000), (3532691509/2000000000), (-6500000000/46366576053), 2⟩],
   [⟨4, (37/140), (223/840), (1/8), (49625727/312500000), (3532691509/2000000000), (-3218750000/46366576053), 2⟩],
   (-420539063000000000/1954698775526737379)⟩

theorem checked5 : input5.check 16 strip222Cell5 strip222Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (37/140), (89/336), (1/8), (338736107/2000000000), (17650791867/10000000000), (-2968750000/46333328643), 2⟩],
   [⟨4, (37/140), (89/336), (3/16), (2325597407/10000000000), (17650791867/10000000000), (-1328125000/46333328643), 2⟩],
   (-5234460624757812500/60752410528998666471)⟩

theorem checked6 : input6.check 16 strip222Cell6 strip222Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (89/336), (223/840), (1/8), (1686318751/10000000000), (3532691509/2000000000), (-3218750000/46366576053), 2⟩],
   [⟨4, (89/336), (223/840), (3/16), (2318067397/10000000000), (3532691509/2000000000), (-1578125000/46366576053), 2⟩],
   (-1193921575087500000/11275293409185061087)⟩

theorem checked7 : input7.check 16 strip222Cell7 strip222Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(43/64),
   [(5/4)],
   [⟨5, (37/140), (89/336), (-13/16), (-7302516521/10000000000), (17650791867/10000000000), (-1328125000/46333328643), 2⟩],
   [⟨5, (37/140), (89/336), (-3/4), (-821100703/1250000000), (17650791867/10000000000), (2500000000000000000000/370666629228092666657307), 2⟩],
   (418897500000/8402342719009)⟩

theorem checked8 : input8.check 16 strip222Cell8 strip222Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(43/64),
   [(5/4)],
   [⟨5, (89/336), (223/840), (-13/16), (-7319463263/10000000000), (3532691509/2000000000), (-1578125000/46366576053), 2⟩],
   [⟨5, (89/336), (223/840), (-3/4), (-3294024859/5000000000), (3532691509/2000000000), (500000000000000000000/370932608508092733152127), 2⟩],
   (446824000000/16167389897763)⟩

theorem checked9 : input9.check 16 strip222Cell9 strip222Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨5, (37/140), (223/840), (-3/4), (-1338531293/2000000000), (3532691509/2000000000), (500000000000000000000/370932608508092733152127), 2⟩],
   [⟨5, (37/140), (223/840), (-1/2), (-3769632279/10000000000), (3532691509/2000000000), (53000000000000000000000/370932608508092733152127), 2⟩],
   (15051511498481898657/42011713595045000000)⟩

theorem checked10 : input10.check 16 strip222Cell10 strip222Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip222Box1.domain 16)
  | 4 => some ⟨strip222Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip222Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip222Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip222Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip222Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip222Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip222Cell10, input10.certify checked10⟩
  | _ => none

theorem covers1 : strip222Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip222
