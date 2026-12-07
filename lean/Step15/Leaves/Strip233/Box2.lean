module

public import Step15.CountPlacement.Strip233

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip233

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (233/840), (39/140), (-1/2), (-2307275259/5000000000), (17362433057/10000000000), (-23750000000000000000000/60768515690996790117581), 3⟩],
   [⟨4, (233/840), (39/140), 0, (36251023/1250000000), (17362433057/10000000000), (-6250000000000000000000/60768515690996790117581), 2⟩],
   (-2036261866192269701935171019498155539/6327436173441966121318750000000000000)⟩

theorem checked10 : input10.check 15 strip233Cell10 strip233Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (233/840), (39/140), 0, (36251023/1250000000), (17362433057/10000000000), (-6250000000000000000000/60768515690996790117581), 2⟩],
   [⟨4, (233/840), (39/140), (1/4), (2820561133/10000000000), (17362433057/10000000000), (156250000000000000000/3798032231535495137037), 2⟩],
   (1196850000000/6030430726787)⟩

theorem checked11 : input11.check 15 strip233Cell11 strip233Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(55/64),
   [0],
   [⟨4, (233/840), (39/140), (1/4), (2820561133/10000000000), (17362433057/10000000000), (156250000000000000000/3798032231535495137037), 2⟩],
   [⟨4, (233/840), (39/140), (1/2), (5336193963/10000000000), (17362433057/10000000000), (78125000000000000000/422003581281721681893), 2⟩],
   (17875934324784543/45409869930625000)⟩

theorem checked12 : input12.check 15 strip233Cell12 strip233Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip233Box2.domain 15)
  | 10 => some ⟨strip233Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip233Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip233Cell12, input12.certify checked12⟩
  | _ => none

theorem covers2 : strip233Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip233
