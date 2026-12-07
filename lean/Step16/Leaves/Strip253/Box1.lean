module

public import Step16.CountPlacement.Strip253

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip253

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (253/840), (127/420), (-5/8), (-3008720063/5000000000), (9185787109/5000000000), (-12156250000/48225382317), 2⟩],
   [⟨5, (253/840), (127/420), (-1/2), (-47560961/100000000), (9185787109/5000000000), (-8875000000/48225382317), 2⟩],
   (-555016605783891577117728521691081717/948348812611254418203125000000000000)⟩

theorem checked6 : input6.check 16 strip253Cell6 strip253Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (253/840), (127/420), (-1/2), (-47560961/100000000), (9185787109/5000000000), (-8875000000/48225382317), 2⟩],
   [⟨5, (253/840), (127/420), (-3/8), (-1739432517/5000000000), (9185787109/5000000000), (-5593750000/48225382317), 2⟩],
   (-99680241794805000000/279193890432753300719)⟩

theorem checked7 : input7.check 16 strip253Cell7 strip253Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (253/840), (127/420), (-3/8), (-1739432517/5000000000), (9185787109/5000000000), (-5593750000/48225382317), 2⟩],
   [⟨5, (253/840), (127/420), (-1/4), (-1095759003/5000000000), (9185787109/5000000000), (-2312500000/48225382317), 2⟩],
   (-35838144063658125000/279193890432753300719)⟩

theorem checked8 : input8.check 16 strip253Cell8 strip253Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (253/840), (127/420), (-1/4), (-1095759003/5000000000), (9185787109/5000000000), (-2312500000/48225382317), 2⟩],
   [⟨5, (253/840), (127/420), 0, (194723033/5000000000), (9185787109/5000000000), (6800000000000000000000/77160611724019290152931), 2⟩],
   (1308986316899398683/3702890116718375000)⟩

theorem checked9 : input9.check 16 strip253Cell9 strip253Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (241443899280769/800000000000000), (127/420), 0, (121533181/2500000000), (9185787109/5000000000), (6800000000000000000000/77160611724019290152931), 2⟩],
   [⟨5, (241443899280769/800000000000000), (127/420), (1/4), (3034280467/10000000000), (9185787109/5000000000), (17300000000000000000000/77160611724019290152931), 3⟩],
   (21846120844398127680000000000000000000/61906259927941101261619213159701011423)⟩

theorem checked10 : input10.check 16 strip253Cell10 strip253Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip253Box1.domain 16)
  | 6 => some ⟨strip253Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip253Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip253Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip253Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip253Cell10, input10.certify checked10⟩
  | _ => none

theorem covers1 : strip253Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip253
