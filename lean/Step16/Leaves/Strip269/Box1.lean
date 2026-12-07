module

public import Step16.CountPlacement.Strip269

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip269

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (269/840), (9/28), (-1/2), (-121999751/250000000), (18680995473/10000000000), (-2812500000/8172935519), 3⟩],
   [⟨5, (269/840), (9/28), 0, (67426809/10000000000), (18680995473/10000000000), (-625000000/8172935519), 2⟩],
   (-113911661395063007820824908821594061861/518056549080424917123906250000000000000)⟩

theorem checked2 : input2.check 16 strip269Cell2 strip269Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (269/840), (77/240), 0, (170357309/10000000000), (9335937137/5000000000), (-125000000/1750488213), 2⟩],
   [⟨5, (269/840), (77/240), (1/16), (401646983/5000000000), (9335937137/5000000000), (-66406250/1750488213), 2⟩],
   (-314770062987000000000/2837960351936892104587)⟩

theorem checked3 : input3.check 16 strip269Cell3 strip269Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (77/240), (9/28), 0, (81916041/5000000000), (18680995473/10000000000), (-625000000/8172935519), 2⟩],
   [⟨5, (77/240), (9/28), (1/16), (398249251/5000000000), (18680995473/10000000000), (-351562500/8172935519), 2⟩],
   (-34655861283500000000/270923753306036133457)⟩

theorem checked4 : input4.check 16 strip269Cell4 strip269Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (269/840), (77/240), (1/16), (401646983/5000000000), (9335937137/5000000000), (-66406250/1750488213), 2⟩],
   [⟨5, (269/840), (77/240), (1/8), (143703477/1000000000), (9335937137/5000000000), (-7812500/1750488213), 2⟩],
   (13963250000/5972030956137)⟩

theorem checked5 : input5.check 16 strip269Cell5 strip269Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (77/240), (9/28), (1/16), (398249251/5000000000), (18680995473/10000000000), (-351562500/8172935519), 2⟩],
   [⟨5, (77/240), (9/28), (1/8), (143007599/1000000000), (18680995473/10000000000), (-78125000/8172935519), 2⟩],
   (-4085341537718750000/270923753306036133457)⟩

theorem checked6 : input6.check 16 strip269Cell6 strip269Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (269/840), (77/240), (1/8), (143703477/1000000000), (9335937137/5000000000), (-7812500/1750488213), 2⟩],
   [⟨5, (269/840), (77/240), (3/16), (414174049/2000000000), (9335937137/5000000000), (1625000000000000000000/56015622828014003905707), 2⟩],
   (747033875000/5972030956137)⟩

theorem checked7 : input7.check 16 strip269Cell7 strip269Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (77/240), (9/28), (1/8), (143007599/1000000000), (18680995473/10000000000), (-78125000/8172935519), 2⟩],
   [⟨5, (77/240), (9/28), (3/16), (515964029/2500000000), (18680995473/10000000000), (3125000000000000000000/130766968332032691742083), 2⟩],
   (777952500000/7323459187121)⟩

theorem checked8 : input8.check 16 strip269Cell8 strip269Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨6, (269/840), (9/28), (-13/16), (-482675743/625000000), (18680995473/10000000000), (3125000000000000000000/130766968332032691742083), 2⟩],
   [⟨6, (269/840), (9/28), (-3/4), (-1397970063/2000000000), (18680995473/10000000000), (2500000000000000000000/43588989444010897247361), 2⟩],
   (1480104500000/5972030956137)⟩

theorem checked9 : input9.check 16 strip269Cell9 strip269Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨6, (269/840), (9/28), (-3/4), (-1397970063/2000000000), (18680995473/10000000000), (2500000000000000000000/43588989444010897247361), 2⟩],
   [⟨6, (269/840), (9/28), (-1/2), (-4080154533/10000000000), (18680995473/10000000000), (25000000000000000000000/130766968332032691742083), 2⟩],
   (17069352552729774577/49766924634475000000)⟩

theorem checked10 : input10.check 16 strip269Cell10 strip269Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip269Box1.domain 16)
  | 2 => some ⟨strip269Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip269Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip269Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip269Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip269Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip269Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip269Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip269Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip269Cell10, input10.certify checked10⟩
  | _ => none

theorem covers1 : strip269Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip269
