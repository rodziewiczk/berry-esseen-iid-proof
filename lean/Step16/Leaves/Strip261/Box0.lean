module

public import Step16.CountPlacement.Strip261

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip261

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨5, (87/280), (131/420), (-13/16), (-979738017/1250000000), (18530846993/10000000000), (-10539062500/24321736677), 3⟩],
   [⟨5, (87/280), (131/420), (-3/4), (-7253469231/10000000000), (18530846993/10000000000), (-9718750000/24321736677), 3⟩],
   (-32454213036301205977848571859522373117/26390502043999094151512500000000000000)⟩

theorem checked0 : input0.check 16 strip261Cell0 strip261Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨5, (87/280), (131/420), (-3/4), (-7253469231/10000000000), (18530846993/10000000000), (-9718750000/24321736677), 3⟩],
   [⟨5, (87/280), (131/420), (-1/2), (-4842305981/10000000000), (18530846993/10000000000), (-6437500000/24321736677), 2⟩],
   (-1708296725289000000000/2111240163519927532121)⟩

theorem checked1 : input1.check 16 strip261Cell1 strip261Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (87/280), (131/420), (-1/2), (-4842305981/10000000000), (18530846993/10000000000), (-6437500000/24321736677), 2⟩],
   [⟨5, (87/280), (131/420), 0, (199099777/10000000000), (18530846993/10000000000), (2000000000000000000000/389147786916097286946729), 2⟩],
   (-337607028055256501490949/527810040879981883030250)⟩

theorem checked2 : input2.check 16 strip261Cell2 strip261Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip261Box0.domain 16)
  | 0 => some ⟨strip261Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip261Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip261Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip261Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip261
