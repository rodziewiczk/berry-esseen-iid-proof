module

public import Step16.CountPlacement.Strip258

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip258

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (43/140), (37/120), 0, (52654027/2000000000), (18472201337/10000000000), (400000000000000000000/11083320804002770830201), 2⟩],
   [⟨5, (43/140), (37/120), (1/4), (1403337493/5000000000), (18472201337/10000000000), (1900000000000000000000/11083320804002770830201), 3⟩],
   (13125455000000/19241204216887)⟩

theorem checked7 : input7.check 16 strip258Cell7 strip258Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(53/64),
   [0],
   [⟨5, (43/140), (37/120), (1/4), (1403337493/5000000000), (18472201337/10000000000), (1900000000000000000000/11083320804002770830201), 3⟩],
   [⟨5, (43/140), (37/120), (1/2), (2645918873/5000000000), (18472201337/10000000000), (3400000000000000000000/11083320804002770830201), 3⟩],
   (22899730000000/19241204216887)⟩

theorem checked8 : input8.check 16 strip258Cell8 strip258Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨6, (43/140), (37/120), (-1/2), (-3485917127/10000000000), (18472201337/10000000000), (3400000000000000000000/11083320804002770830201), 3⟩],
   [⟨6, (43/140), (37/120), 0, (275058909/1250000000), (18472201337/10000000000), (6400000000000000000000/11083320804002770830201), 4⟩],
   (15252789992246188921/12025752635554375000)⟩

theorem checked9 : input9.check 16 strip258Cell9 strip258Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip258Box2.domain 16)
  | 7 => some ⟨strip258Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip258Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip258Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip258Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip258
