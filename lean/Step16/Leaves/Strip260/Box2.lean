module

public import Step16.CountPlacement.Strip260

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip260

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (13/42), (87/280), 0, (109779323/5000000000), (18511441581/10000000000), (500000000000000000000/32395022772008098755693), 2⟩],
   [⟨5, (13/42), (87/280), (1/4), (2761156723/10000000000), (18511441581/10000000000), (1625000000000000000000/10798340924002699585231), 2⟩],
   (174540625000/290476821973)⟩

theorem checked8 : input8.check 16 strip260Cell8 strip260Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(53/64),
   [0],
   [⟨5, (13/42), (87/280), (1/4), (2761156723/10000000000), (18511441581/10000000000), (1625000000000000000000/10798340924002699585231), 2⟩],
   [⟨5, (13/42), (87/280), (1/2), (2625849577/5000000000), (18511441581/10000000000), (250000000000000000000/875541156000218885289), 3⟩],
   (321154750000/290476821973)⟩

theorem checked9 : input9.check 16 strip260Cell9 strip260Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(21/32),
   [1],
   [⟨6, (13/42), (87/280), (-1/2), (-1804232887/5000000000), (18511441581/10000000000), (250000000000000000000/875541156000218885289), 3⟩],
   [⟨6, (13/42), (87/280), 0, (2052039959/10000000000), (18511441581/10000000000), (6000000000000000000000/10798340924002699585231), 4⟩],
   (554266755398119827/446887418420000000)⟩

theorem checked10 : input10.check 16 strip260Cell10 strip260Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip260Box2.domain 16)
  | 8 => some ⟨strip260Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip260Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip260Cell10, input10.certify checked10⟩
  | _ => none

theorem covers2 : strip260Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip260
