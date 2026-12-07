module

public import Step15.CountPlacement.Strip339

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip339

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input13 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (113/280), (1357/3360), 0, 0, (19003638073/10000000000), (-4062500000000000000000/133025466494570569667699), 2⟩, ⟨6, (1357/3360), (97/240), 0, 0, (19005892727/10000000000), (-1562500000000000000/47514731810087373957), 2⟩, ⟨6, (97/240), (453/1120), 0, 0, (4752035031/2500000000), (-62500000000000000000/1774093077814975852641), 2⟩, ⟨6, (453/1120), (17/42), 0, 0, (9505190133/5000000000), (-2500000000000000000000/66536330926213981060011), 2⟩],
   [⟨6, (113/280), (17/42), (1/2), (4945871437/10000000000), (9505190133/5000000000), (312500000000000000000/1386173561245554216219), 3⟩],
   (33239340874973179247/46291829498858500000)⟩

theorem checked13 : input13.check 15 strip339Cell13 strip339Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip339Box1.domain 15)
  | 13 => some ⟨strip339Cell13, input13.certify checked13⟩
  | _ => none

theorem covers1 : strip339Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip339
