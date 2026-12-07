module

public import Step15.CountPlacement.Strip272

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip272

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input21 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (34/105), (13/40), 0, (51409393/2000000000), (9070039967/5000000000), (39062500000000000000/566877497951678666931), 2⟩],
   [⟨5, (34/105), (13/40), (1/4), (350293823/1250000000), (9070039967/5000000000), (39062500000000000000/188959165983892888977), 2⟩],
   (2159940234375/2823947432926)⟩

theorem checked21 : input21.check 15 strip272Cell21 strip272Box2.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(13/16),
   [0],
   [⟨5, (34/105), (13/40), (1/4), (350293823/1250000000), (9070039967/5000000000), (39062500000000000000/188959165983892888977), 2⟩],
   [⟨5, (34/105), (13/40), (1/2), (5276273161/10000000000), (9070039967/5000000000), (195312500000000000000/566877497951678666931), 3⟩],
   (112358519120883267981/90366317853632000000)⟩

theorem checked22 : input22.check 15 strip272Cell22 strip272Box2.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(5/8),
   [1],
   [⟨6, (243068527071521/750000000000000), (13/40), (-1/2), (-1670935341/5000000000), (9070039967/5000000000), (195312500000000000000/566877497951678666931), 3⟩],
   [⟨6, (243068527071521/750000000000000), (13/40), 0, (591312853/2500000000), (9070039967/5000000000), (39062500000000000000/62986388661297629659), 4⟩],
   (12571441899490161562500000000000000000/10117678095710222622220933492619644483)⟩

theorem checked23 : input23.check 15 strip272Cell23 strip272Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip272Box2.domain 15)
  | 21 => some ⟨strip272Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip272Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip272Cell23, input23.certify checked23⟩
  | _ => none

theorem covers2 : strip272Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip272
