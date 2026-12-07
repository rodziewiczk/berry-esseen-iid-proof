module

public import Step16.CountPlacement.Strip238

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip238

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (17/60), (239/840), (-1/2), (-4411682949/10000000000), (4511873351/2500000000), (-1105000000/1894986807), 3⟩],
   [⟨4, (17/60), (239/840), 0, (240620873/10000000000), (4511873351/2500000000), (-580000000/1894986807), 2⟩],
   (-96943972033775354897231272564336719/100781037174852690935546875000000000)⟩

theorem checked4 : input4.check 16 strip238Cell4 strip238Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (17/60), (239/840), 0, (240620873/10000000000), (4511873351/2500000000), (-580000000/1894986807), 2⟩],
   [⟨4, (17/60), (239/840), (1/8), (369323499/2500000000), (4511873351/2500000000), (-448750000/1894986807), 2⟩],
   (-40038727453200000000/51599891033524577759)⟩

theorem checked5 : input5.check 16 strip238Cell5 strip238Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (17/60), (159/560), (1/8), (63166267/400000000), (18036103249/10000000000), (-203125000/876755019), 2⟩],
   [⟨4, (17/60), (159/560), (3/16), (8826437/40000000), (18036103249/10000000000), (-1554687500/7890795171), 2⟩],
   (-135898973867165386194723/193183906475961236000000)⟩

theorem checked6 : input6.check 16 strip238Cell6 strip238Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (159/560), (239/840), (1/8), (78970631/500000000), (4511873351/2500000000), (-448750000/1894986807), 2⟩],
   [⟨4, (159/560), (239/840), (3/16), (2206758449/10000000000), (4511873351/2500000000), (-383125000/1894986807), 2⟩],
   (-526080963417411363263924181/750104298314294015808500000)⟩

theorem checked7 : input7.check 16 strip238Cell7 strip238Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (4549403919655243/16000000000000000), (239/840), (-13/16), (-1522239667/2000000000), (4511873351/2500000000), (-383125000/1894986807), 2⟩],
   [⟨5, (4549403919655243/16000000000000000), (239/840), (-3/4), (-347396677/500000000), (4511873351/2500000000), (-317500000/1894986807), 2⟩],
   (-7735726640814733942772762148232499492230365483598491/10943965689479612699067702381569179970958606134937500)⟩

theorem checked8 : input8.check 16 strip238Cell8 strip238Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip238Box1.domain 16)
  | 4 => some ⟨strip238Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip238Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip238Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip238Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip238Cell8, input8.certify checked8⟩
  | _ => none

theorem covers1 : strip238Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip238
