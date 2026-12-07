module

public import Step15.CountPlacement.Strip320

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip320

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(51/64),
   [(3/2)],
   [⟨6, (8/21), (107/280), (-3/4), (-470949437/625000000), (9409629919/5000000000), (-6750000000000000000000/26346963767585540034151), 2⟩],
   [⟨6, (8/21), (107/280), (-1/2), (-2494254967/5000000000), (9409629919/5000000000), (-3250000000000000000000/26346963767585540034151), 2⟩],
   (-4264343772779640978515206826983289979/13218997387295456224000000000000000000)⟩

theorem checked4 : input4.check 15 strip320Cell4 strip320Box2.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(51/64),
   [(3/2)],
   [⟨6, (8/21), (107/280), (-1/2), (-2494254967/5000000000), (9409629919/5000000000), (-3250000000000000000000/26346963767585540034151), 2⟩],
   [⟨6, (8/21), (107/280), (-1/4), (-599953961/2500000000), (9409629919/5000000000), (9765625000000000000/1029178272383379667017), 2⟩],
   (1570865625/25252287112)⟩

theorem checked5 : input5.check 15 strip320Cell5 strip320Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(51/64),
   [(7/4)],
   [⟨6, (8/21), (107/280), (-1/4), (-599953961/2500000000), (9409629919/5000000000), (9765625000000000000/1029178272383379667017), 2⟩],
   [⟨6, (8/21), (107/280), (-1/8), (-1103839147/10000000000), (9409629919/5000000000), (78125000000000000000/1029178272383379667017), 2⟩],
   (14137790625/50504574224)⟩

theorem checked6 : input6.check 15 strip320Cell6 strip320Box2.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(51/64),
   [2],
   [⟨6, (8/21), (107/280), (-1/8), (-1103839147/10000000000), (9409629919/5000000000), (78125000000000000000/1029178272383379667017), 2⟩],
   [⟨6, (8/21), (107/280), (-1/16), (-114485109/2500000000), (9409629919/5000000000), (112304687500000000000/1029178272383379667017), 2⟩],
   (181080445151736422649/505045742240000000000)⟩

theorem checked7 : input7.check 15 strip320Cell7 strip320Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(51/64),
   [2],
   [⟨6, (1432913256133309/3750000000000000), (107/280), (-1/16), (-288944651/10000000000), (9409629919/5000000000), (112304687500000000000/1029178272383379667017), 2⟩],
   [⟨6, (1432913256133309/3750000000000000), (107/280), 0, (353730461/10000000000), (9409629919/5000000000), (48828125000000000000/343059424127793222339), 2⟩],
   (151953918125450139843750000000000000000/424549589359251327350135157669017641889)⟩

theorem checked8 : input8.check 15 strip320Cell8 strip320Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip320Box2.domain 15)
  | 4 => some ⟨strip320Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip320Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip320Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip320Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip320Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip320Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip320
