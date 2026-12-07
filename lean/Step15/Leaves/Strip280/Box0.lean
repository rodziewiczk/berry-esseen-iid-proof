module

public import Step15.CountPlacement.Strip280

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip280

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨5, (1/3), (2506183531347457/7500000000000000), (-13/16), (-39218077/50000000), (18268676721/10000000000), (-4124335313474570000000/9134338359507517494761), 3⟩],
   [⟨5, (1/3), (2506183531347457/7500000000000000), (-3/4), (-1452821269/2000000000), (18268676721/10000000000), (-3811835313474570000000/9134338359507517494761), 3⟩],
   (-93335409465872664966223852933608093750/77043726806822409825817377427580351503)⟩

theorem checked0 : input0.check 15 strip280Cell0 strip280Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨5, (1/3), (281/840), (-3/4), (-7317703417/10000000000), (18273654413/10000000000), (-335937500000000000000/799472380389069362367), 3⟩],
   [⟨5, (1/3), (281/840), (-1/2), (-985055781/2000000000), (18273654413/10000000000), (-226562500000000000000/799472380389069362367), 2⟩],
   (-4460962438554366767517522153782060559/5527759178649733100000000000000000000)⟩

theorem checked1 : input1.check 15 strip280Cell1 strip280Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (1/3), (281/840), (-1/2), (-985055781/2000000000), (18273654413/10000000000), (-226562500000000000000/799472380389069362367), 2⟩],
   [⟨5, (1/3), (281/840), 0, (12339043/1250000000), (18273654413/10000000000), (-7812500000000000000/799472380389069362367), 2⟩],
   (-43737815784259221060351/70755317486716583680000)⟩

theorem checked2 : input2.check 15 strip280Cell2 strip280Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip280Box0.domain 15)
  | 0 => some ⟨strip280Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip280Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip280Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip280Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip280
