module

public import Step16.CountPlacement.Strip252

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip252

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input14 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (3/10), (253/840), (-1/2), (-4741335001/10000000000), (3670202377/2000000000), (-16750000000/96342812391), 2⟩],
   [⟨5, (3/10), (253/840), 0, (417688931/10000000000), (3670202377/2000000000), (9500000000000000000000/96342812412024085703103), 2⟩],
   (19947500000/48117044787)⟩

theorem checked14 : input14.check 16 strip252Cell14 strip252Box2.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (3/10), (253/840), 0, (417688931/10000000000), (3670202377/2000000000), (9500000000000000000000/96342812412024085703103), 2⟩],
   [⟨5, (3/10), (253/840), (1/4), (370852363/1250000000), (3670202377/2000000000), (22625000000000000000000/96342812412024085703103), 3⟩],
   (14960625000/16039014929)⟩

theorem checked15 : input15.check 16 strip252Cell15 strip252Box2.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(51/64),
   [0],
   [⟨5, (3/10), (253/840), (1/4), (370852363/1250000000), (3670202377/2000000000), (22625000000000000000000/96342812412024085703103), 3⟩],
   [⟨5, (3/10), (253/840), (1/2), (2717904233/5000000000), (3670202377/2000000000), (3250000000000000000000/8758437492002189609373), 3⟩],
   (5303330317181340793/3849363582960000000)⟩

theorem checked16 : input16.check 16 strip252Cell16 strip252Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip252Box2.domain 16)
  | 14 => some ⟨strip252Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip252Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip252Cell16, input16.certify checked16⟩
  | _ => none

theorem covers2 : strip252Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip252
