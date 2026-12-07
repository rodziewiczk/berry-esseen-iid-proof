module

public import Step16.CountPlacement.Strip233

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip233

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (233/840), (39/140), 0, (121778709/5000000000), (8965921877/5000000000), (-4000000000/15690363283), 2⟩],
   [⟨4, (233/840), (39/140), (1/4), (1372368351/5000000000), (8965921877/5000000000), (-1812500000/15690363283), 2⟩],
   (-90900312881020542791829231073918873081/238287696277195832706562500000000000000)⟩

theorem checked7 : input7.check 16 strip233Cell7 strip233Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(15/16),
   [0],
   [⟨4, (233/840), (39/140), (1/4), (1372368351/5000000000), (8965921877/5000000000), (-1812500000/15690363283), 2⟩],
   [⟨4, (233/840), (39/140), (1/2), (5286457273/10000000000), (8965921877/5000000000), (1000000000000000000000/41840968764010460242191), 2⟩],
   (829816000000/6030430726787)⟩

theorem checked8 : input8.check 16 strip233Cell8 strip233Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨5, (233/840), (39/140), (-1/2), (-1065415073/2500000000), (8965921877/5000000000), (1000000000000000000000/41840968764010460242191), 2⟩],
   [⟨5, (233/840), (39/140), 0, (586165879/5000000000), (8965921877/5000000000), (38000000000000000000000/125522906292031380726573), 3⟩],
   (6542667546949696239/18845096021209375000)⟩

theorem checked9 : input9.check 16 strip233Cell9 strip233Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip233Box1.domain 16)
  | 7 => some ⟨strip233Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip233Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip233Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip233Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip233
