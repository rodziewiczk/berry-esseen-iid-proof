module

public import Step16.CountPlacement.Strip223

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip223

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(7/8),
   [(3/2)],
   [⟨4, (223/840), (4/15), (-3/4), (-674978977/1000000000), (17688665549/10000000000), (-7625000000/13266499161), 3⟩],
   [⟨4, (223/840), (4/15), (-1/2), (-2260308833/5000000000), (17688665549/10000000000), (-5750000000/13266499161), 3⟩],
   (-5797254110551766137550408632167264528483/4167786320743474032310000000000000000000)⟩

theorem checked2 : input2.check 16 strip223Cell2 strip223Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨4, (223/840), (4/15), (-1/2), (-2260308833/5000000000), (17688665549/10000000000), (-5750000000/13266499161), 3⟩],
   [⟨4, (223/840), (4/15), (-3/8), (-3350921337/10000000000), (17688665549/10000000000), (-4812500000/13266499161), 3⟩],
   (-25661455207312500000/21935717477597231749)⟩

theorem checked3 : input3.check 16 strip223Cell3 strip223Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (223/840), (4/15), (-3/8), (-3350921337/10000000000), (17688665549/10000000000), (-4812500000/13266499161), 3⟩],
   [⟨4, (223/840), (4/15), (-1/4), (-2150865281/10000000000), (17688665549/10000000000), (-3875000000/13266499161), 2⟩],
   (-21148324126101562500/21935717477597231749)⟩

theorem checked4 : input4.check 16 strip223Cell4 strip223Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (223/840), (4/15), (-1/4), (-2150865281/10000000000), (17688665549/10000000000), (-3875000000/13266499161), 2⟩],
   [⟨4, (223/840), (4/15), 0, (318093849/10000000000), (17688665549/10000000000), (-2000000000/13266499161), 2⟩],
   (-2411011178098755842413233/3402274547545693087600000)⟩

theorem checked5 : input5.check 16 strip223Cell5 strip223Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip223Box1.domain 16)
  | 2 => some ⟨strip223Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip223Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip223Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip223Cell5, input5.certify checked5⟩
  | _ => none

theorem covers1 : strip223Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip223
