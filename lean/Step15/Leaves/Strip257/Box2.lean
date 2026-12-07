module

public import Step15.CountPlacement.Strip257

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip257

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input17 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (257/840), (43/140), (-13/16), (-3951945503/5000000000), (17866426159/10000000000), (-29375000000000000000000/125064983085782489968253), 2⟩],
   [⟨5, (257/840), (43/140), (-3/4), (-1812783199/2500000000), (17866426159/10000000000), (-25000000000000000000000/125064983085782489968253), 2⟩],
   (-3166289847445975774037094746337544841/5036569626616757973906250000000000000)⟩

theorem checked17 : input17.check 15 strip257Cell17 strip257Box2.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (257/840), (43/140), (-3/4), (-1812783199/2500000000), (17866426159/10000000000), (-25000000000000000000000/125064983085782489968253), 2⟩],
   [⟨5, (257/840), (43/140), (-1/2), (-4602138691/10000000000), (17866426159/10000000000), (-7500000000000000000000/125064983085782489968253), 2⟩],
   (-5339027525781250000/32234045610347251033)⟩

theorem checked18 : input18.check 15 strip257Cell18 strip257Box2.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(3/4),
   [(7/4)],
   [⟨5, (257/840), (43/140), (-1/2), (-4602138691/10000000000), (17866426159/10000000000), (-7500000000000000000000/125064983085782489968253), 2⟩],
   [⟨5, (257/840), (43/140), 0, (709150393/10000000000), (17866426159/10000000000), (429687500000000000000/1954140361139463516117), 3⟩],
   (44037338491286378343/115072614510606500000)⟩

theorem checked19 : input19.check 15 strip257Cell19 strip257Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip257Box2.domain 15)
  | 17 => some ⟨strip257Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip257Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip257Cell19, input19.certify checked19⟩
  | _ => none

theorem covers2 : strip257Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip257
