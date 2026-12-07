module

public import Step15.CountPlacement.Strip235

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip235

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (47/168), (59/210), (-1/2), (-4617252273/10000000000), (17407676781/10000000000), (-50000000000000000000000/121853737441729417215833), 3⟩],
   [⟨4, (47/168), (59/210), 0, (65298279/2500000000), (17407676781/10000000000), (-15000000000000000000000/121853737441729417215833), 2⟩],
   (-97476520905971536309631962561356831/249511772512259676718750000000000000)⟩

theorem checked8 : input8.check 15 strip235Cell8 strip235Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (47/168), (59/210), 0, (65298279/2500000000), (17407676781/10000000000), (-15000000000000000000000/121853737441729417215833), 2⟩],
   [⟨4, (47/168), (59/210), (1/4), (557681343/2000000000), (17407676781/10000000000), (39062500000000000000/1903964647951121299047), 2⟩],
   (377007750000/3190990958221)⟩

theorem checked9 : input9.check 15 strip235Cell9 strip235Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(7/8),
   [0],
   [⟨4, (47/168), (59/210), (1/4), (557681343/2000000000), (17407676781/10000000000), (39062500000000000000/1903964647951121299047), 2⟩],
   [⟨4, (47/168), (59/210), (1/2), (5308197693/10000000000), (17407676781/10000000000), (312500000000000000000/1903964647951121299047), 2⟩],
   (31228479717652585053/79774773955525000000)⟩

theorem checked10 : input10.check 15 strip235Cell10 strip235Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip235Box2.domain 15)
  | 8 => some ⟨strip235Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip235Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip235Cell10, input10.certify checked10⟩
  | _ => none

theorem covers2 : strip235Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip235
