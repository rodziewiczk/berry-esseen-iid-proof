module

public import Step16.CountPlacement.Strip276

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip276

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input48 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (23/70), (79/240), 0, 0, (1879642401/1000000000), (-1000000000/7048659003), 2⟩, ⟨5, (79/240), (277/840), 0, 0, (18805062763/10000000000), (-50000000/340436481), 2⟩],
   [⟨5, (23/70), (277/840), (1/2), (252647869/500000000), (18805062763/10000000000), (47000000000000000000000/394906318044098726579511), 2⟩],
   (339107500000/725341390991)⟩

theorem checked48 : input48.check 16 strip276Cell48 strip276Box2.domain := by decide +kernel

def input49 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨6, (23/70), (277/840), (-1/2), (-4367849877/10000000000), (18805062763/10000000000), (47000000000000000000000/394906318044098726579511), 2⟩],
   [⟨6, (23/70), (277/840), 0, (136183133/1250000000), (18805062763/10000000000), (152000000000000000000000/394906318044098726579511), 3⟩],
   (55862379007316479/51810099356500000)⟩

theorem checked49 : input49.check 16 strip276Cell49 strip276Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip276Box2.domain 16)
  | 48 => some ⟨strip276Cell48, input48.certify checked48⟩
  | 49 => some ⟨strip276Cell49, input49.certify checked49⟩
  | _ => none

theorem covers2 : strip276Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip276
