module

public import Step16.CountPlacement.Strip241

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip241

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input24 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (241/840), (4592001244895043/16000000000000000), (-1/2), (-134679391/312500000), (18094464707/10000000000), (-92001244895043/1809446470400000), 2⟩],
   [⟨5, (241/840), (4592001244895043/16000000000000000), (-1/4), (-1634932621/10000000000), (18094464707/10000000000), (1579987551049570000000/18094464708004523616177), 2⟩],
   (224529060000000/652959900609673)⟩

theorem checked24 : input24.check 16 strip241Cell24 strip241Box4.domain := by decide +kernel

def input25 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (241/840), (121/420), (-1/4), (-1841255387/10000000000), (9057513387/5000000000), (14750000000000000000000/190207781148047551945287), 2⟩],
   [⟨5, (241/840), (121/420), 0, (160120891/2000000000), (9057513387/5000000000), (41000000000000000000000/190207781148047551945287), 3⟩],
   (576402960000000/652959900609673)⟩

theorem checked25 : input25.check 16 strip241Cell25 strip241Box4.domain := by decide +kernel

def input26 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (241/840), (121/420), 0, (160120891/2000000000), (9057513387/5000000000), (41000000000000000000000/190207781148047551945287), 3⟩],
   [⟨5, (241/840), (121/420), (1/2), (90619639/156250000), (9057513387/5000000000), (8500000000000000000000/17291616468004322904117), 4⟩],
   (13039044801526359/8682977401724375)⟩

theorem checked26 : input26.check 16 strip241Cell26 strip241Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip241Box4.domain 16)
  | 24 => some ⟨strip241Cell24, input24.certify checked24⟩
  | 25 => some ⟨strip241Cell25, input25.certify checked25⟩
  | 26 => some ⟨strip241Cell26, input26.certify checked26⟩
  | _ => none

theorem covers4 : strip241Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step16.Leaves.Strip241
