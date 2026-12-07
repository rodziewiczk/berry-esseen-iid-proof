module

public import Step15.CountPlacement.Strip277

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip277

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (277/840), (139/420), 0, (75963091/5000000000), (4556138399/2500000000), (15625000000000000000/797324219888689504683), 2⟩],
   [⟨5, (277/840), (139/420), (1/4), (2694148613/10000000000), (4556138399/2500000000), (125000000000000000000/797324219888689504683), 2⟩],
   (42727545000000/73316708562119)⟩

theorem checked9 : input9.check 15 strip277Cell9 strip277Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(53/64),
   [0],
   [⟨5, (277/840), (139/420), (1/4), (2694148613/10000000000), (4556138399/2500000000), (125000000000000000000/797324219888689504683), 2⟩],
   [⟨5, (277/840), (139/420), (1/2), (2591182877/5000000000), (4556138399/2500000000), (78125000000000000000/265774739962896501561), 3⟩],
   (77914935000000/73316708562119)⟩

theorem checked10 : input10.check 15 strip277Cell10 strip277Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨6, (277/840), (139/420), (-1/2), (-3678614463/10000000000), (4556138399/2500000000), (78125000000000000000/265774739962896501561), 3⟩],
   [⟨6, (277/840), (139/420), 0, (394750977/2000000000), (4556138399/2500000000), (453125000000000000000/797324219888689504683), 4⟩],
   (132699422709230988933/114557357128310937500)⟩

theorem checked11 : input11.check 15 strip277Cell11 strip277Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip277Box2.domain 15)
  | 9 => some ⟨strip277Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip277Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip277Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip277Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip277
