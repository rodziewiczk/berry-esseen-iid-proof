module

public import Step16.CountPlacement.Strip240

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip240

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input18 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (2/7), (241/840), 0, (61390109/2500000000), (18092668991/10000000000), (-31000000000/94986512187), 3⟩],
   [⟨4, (2/7), (241/840), (1/4), (1368324683/5000000000), (18092668991/10000000000), (-17875000000/94986512187), 2⟩],
   (-55392619097146255950021936902066768139/87280145620111620500000000000000000000)⟩

theorem checked18 : input18.check 16 strip240Cell18 strip240Box2.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(31/32),
   [0],
   [⟨4, (2/7), (241/840), (1/4), (1368324683/5000000000), (18092668991/10000000000), (-17875000000/94986512187), 2⟩],
   [⟨4, (2/7), (241/840), (1/2), (5293257603/10000000000), (18092668991/10000000000), (-4750000000/94986512187), 2⟩],
   (-24687083527968750/174560291240223241)⟩

theorem checked19 : input19.check 16 strip240Cell19 strip240Box2.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(3/4),
   [(7/4)],
   [⟨5, (2/7), (241/840), (-1/2), (-4486189997/10000000000), (18092668991/10000000000), (-4750000000/94986512187), 2⟩],
   [⟨5, (2/7), (241/840), 0, (842469603/10000000000), (18092668991/10000000000), (125000000000000000000/552247164000138061791), 3⟩],
   (156363574724465073/447281140000000000)⟩

theorem checked20 : input20.check 16 strip240Cell20 strip240Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip240Box2.domain 16)
  | 18 => some ⟨strip240Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip240Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip240Cell20, input20.certify checked20⟩
  | _ => none

theorem covers2 : strip240Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip240
