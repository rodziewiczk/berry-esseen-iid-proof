module

public import Step15.CountPlacement.Strip263

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip263

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input16 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨4, (263/840), (11/35), (-1/2), (-4358475499/10000000000), (3595916051/2000000000), (-85000000000000000000000/125857061758933432895891), 4⟩],
   [⟨4, (263/840), (11/35), 0, (207778107/10000000000), (3595916051/2000000000), (-50000000000000000000000/125857061758933432895891), 3⟩],
   (-290234995326520077462054738668384249/247558916473510704570312500000000000)⟩

theorem checked16 : input16.check 15 strip263Cell16 strip263Box2.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨4, (263/840), (11/35), 0, (207778107/10000000000), (3595916051/2000000000), (-50000000000000000000000/125857061758933432895891), 3⟩],
   [⟨4, (263/840), (11/35), (1/4), (67520801/250000000), (3595916051/2000000000), (-32500000000000000000000/125857061758933432895891), 2⟩],
   (-14518818734375000000/19012524785165622111)⟩

theorem checked17 : input17.check 15 strip263Cell17 strip263Box2.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(65/64),
   [0],
   [⟨4, (263/840), (11/35), (1/4), (67520801/250000000), (3595916051/2000000000), (-32500000000000000000000/125857061758933432895891), 2⟩],
   [⟨4, (263/840), (11/35), (1/2), (1321219621/2500000000), (3595916051/2000000000), (-15000000000000000000000/125857061758933432895891), 2⟩],
   (-6566341744618571149703/10140013218754998459200)⟩

theorem checked18 : input18.check 15 strip263Cell18 strip263Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip263Box2.domain 15)
  | 16 => some ⟨strip263Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip263Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip263Cell18, input18.certify checked18⟩
  | _ => none

theorem covers2 : strip263Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip263
