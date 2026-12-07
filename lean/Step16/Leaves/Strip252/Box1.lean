module

public import Step16.CountPlacement.Strip252

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip252

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (3/10), (253/840), (-5/8), (-3004092633/5000000000), (3670202377/2000000000), (-23312500000/96342812391), 2⟩],
   [⟨5, (3/10), (253/840), (-1/2), (-4741335001/10000000000), (3670202377/2000000000), (-16750000000/96342812391), 2⟩],
   (-172422520505792890885388878444619937/312566649741464027500000000000000000)⟩

theorem checked10 : input10.check 16 strip252Cell10 strip252Box1.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (3/10), (253/840), (-1/2), (-4741335001/10000000000), (3670202377/2000000000), (-16750000000/96342812391), 2⟩],
   [⟨5, (3/10), (253/840), (-3/8), (-3459398673/10000000000), (3670202377/2000000000), (-10187500000/96342812391), 2⟩],
   (-121287317937500000/375079979689756833)⟩

theorem checked11 : input11.check 16 strip252Cell11 strip252Box1.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (3/10), (253/840), (-3/8), (-3459398673/10000000000), (3670202377/2000000000), (-10187500000/96342812391), 2⟩],
   [⟨5, (3/10), (253/840), (-1/4), (-1084099569/5000000000), (3670202377/2000000000), (-3625000000/96342812391), 2⟩],
   (-244925420992187500/2625559857828297831)⟩

theorem checked12 : input12.check 16 strip252Cell12 strip252Box1.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (3/10), (253/840), (-1/4), (-1084099569/5000000000), (3670202377/2000000000), (-3625000000/96342812391), 2⟩],
   [⟨5, (3/10), (253/840), 0, (417688931/10000000000), (3670202377/2000000000), (9500000000000000000000/96342812412024085703103), 2⟩],
   (454759689237008541/1283121194320000000)⟩

theorem checked13 : input13.check 16 strip252Cell13 strip252Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip252Box1.domain 16)
  | 10 => some ⟨strip252Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip252Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip252Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip252Cell13, input13.certify checked13⟩
  | _ => none

theorem covers1 : strip252Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip252
