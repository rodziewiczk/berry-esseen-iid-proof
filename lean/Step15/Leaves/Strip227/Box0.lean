module

public import Step15.CountPlacement.Strip227

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip227

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(53/64),
   [(5/4)],
   [⟨4, (227/840), (19/70), (-3/4), (-3465632801/5000000000), (17223026827/10000000000), (-14375000000000000000000/30140296941709552201849), 3⟩],
   [⟨4, (227/840), (19/70), (-1/2), (-4587207117/10000000000), (17223026827/10000000000), (-10000000000000000000000/30140296941709552201849), 2⟩],
   (-2797826424219262282444034845365982661/2795173769451404395120000000000000000)⟩

theorem checked0 : input0.check 15 strip227Cell0 strip227Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨4, (227/840), (19/70), (-1/2), (-4587207117/10000000000), (17223026827/10000000000), (-10000000000000000000000/30140296941709552201849), 2⟩],
   [⟨4, (227/840), (19/70), (-3/8), (-3369017893/10000000000), (17223026827/10000000000), (-7812500000000000000000/30140296941709552201849), 2⟩],
   (-28683069154687500000/34939672118142554939)⟩

theorem checked1 : input1.check 15 strip227Cell1 strip227Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [(3/2)],
   [⟨4, (227/840), (19/70), (-3/8), (-3369017893/10000000000), (17223026827/10000000000), (-7812500000000000000000/30140296941709552201849), 2⟩],
   [⟨4, (227/840), (19/70), (-5/16), (-2750871497/10000000000), (17223026827/10000000000), (-6718750000000000000000/30140296941709552201849), 2⟩],
   (-25057785341845703125/34939672118142554939)⟩

theorem checked2 : input2.check 15 strip227Cell2 strip227Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨4, (227/840), (19/70), (-5/16), (-2750871497/10000000000), (17223026827/10000000000), (-6718750000000000000000/30140296941709552201849), 2⟩],
   [⟨4, (227/840), (19/70), (-1/4), (-531926249/2500000000), (17223026827/10000000000), (-5625000000000000000000/30140296941709552201849), 2⟩],
   (-25366876909766811991376203/35778224248977976257536000)⟩

theorem checked3 : input3.check 15 strip227Cell3 strip227Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip227Box0.domain 15)
  | 0 => some ⟨strip227Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip227Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip227Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip227Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip227Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip227
