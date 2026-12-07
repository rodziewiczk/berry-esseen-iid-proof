module

public import Step16.CountPlacement.Strip226

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip226

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input117 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (113/420), (181/672), (3/16), (2325267587/10000000000), (4436196353/2500000000), (-400390625/5822507712), 2⟩],
   [⟨4, (113/420), (181/672), (7/32), (2641383253/10000000000), (4436196353/2500000000), (-595703125/11645015424), 2⟩],
   (-335347744794070604479354796820817122876033/1886447672561925786296800000000000000000000)⟩

theorem checked117 : input117.check 16 strip226Cell117 strip226Box5.domain := by decide +kernel

def input118 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (181/672), (151/560), (3/16), (116122937/500000000), (110943563/62500000), (-2218750000/31064197633), 2⟩],
   [⟨4, (181/672), (151/560), (7/32), (164909973/625000000), (110943563/62500000), (-1671875000/31064197633), 2⟩],
   (-7870253458689070789404322416789636484213/41991435929803938300937500000000000000000)⟩

theorem checked118 : input118.check 16 strip226Cell118 strip226Box5.domain := by decide +kernel

def input119 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (113/420), (151/560), (-25/32), (-7069830721/10000000000), (110943563/62500000), (-1671875000/31064197633), 2⟩],
   [⟨5, (113/420), (151/560), (-3/4), (-41948937/62500000), (110943563/62500000), (-1125000000/31064197633), 2⟩],
   (-5933195903758046875/52452652634612539023)⟩

theorem checked119 : input119.check 16 strip226Cell119 strip226Box5.domain := by decide +kernel

def input120 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (151/560), (907/3360), (3/16), (2319712121/10000000000), (8878572307/5000000000), (-6906250000/93225009213), 2⟩],
   [⟨4, (151/560), (907/3360), (7/32), (2635798297/10000000000), (8878572307/5000000000), (-5265625000/93225009213), 2⟩],
   (-4604947136797632920580669391237656304977/23367662390493005170787500000000000000000)⟩

theorem checked120 : input120.check 16 strip226Cell120 strip226Box5.domain := by decide +kernel

def input121 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (907/3360), (227/840), (3/16), (2317027559/10000000000), (8881654511/5000000000), (-1431250000/18651474471), 2⟩],
   [⟨4, (907/3360), (227/840), (7/32), (1316549639/5000000000), (8881654511/5000000000), (-1103125000/18651474471), 2⟩],
   (-35624148349675531600988539329542425419699/172358706502035015052131250000000000000000)⟩

theorem checked121 : input121.check 16 strip226Cell121 strip226Box5.domain := by decide +kernel

def input122 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (151/560), (227/840), (-25/32), (-3542462441/5000000000), (8881654511/5000000000), (-1103125000/18651474471), 2⟩],
   [⟨5, (151/560), (227/840), (-3/4), (-3364004917/5000000000), (8881654511/5000000000), (-775000000/18651474471), 2⟩],
   (-1115628433583737500000/8420566578714971641279)⟩

theorem checked122 : input122.check 16 strip226Cell122 strip226Box5.domain := by decide +kernel

def input123 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (113/420), (227/840), (-3/4), (-1366356477/2000000000), (8881654511/5000000000), (-775000000/18651474471), 2⟩],
   [⟨5, (113/420), (227/840), (-1/2), (-198518807/500000000), (8881654511/5000000000), (4625000000000000000000/46628686188011657171547), 2⟩],
   (181585919616126283797/512807871971530000000)⟩

theorem checked123 : input123.check 16 strip226Cell123 strip226Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip226Box5.domain 16)
  | 117 => some ⟨strip226Cell117, input117.certify checked117⟩
  | 118 => some ⟨strip226Cell118, input118.certify checked118⟩
  | 119 => some ⟨strip226Cell119, input119.certify checked119⟩
  | 120 => some ⟨strip226Cell120, input120.certify checked120⟩
  | 121 => some ⟨strip226Cell121, input121.certify checked121⟩
  | 122 => some ⟨strip226Cell122, input122.certify checked122⟩
  | 123 => some ⟨strip226Cell123, input123.certify checked123⟩
  | _ => none

theorem covers5 : strip226Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step16.Leaves.Strip226
