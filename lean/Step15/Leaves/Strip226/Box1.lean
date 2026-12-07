module

public import Step15.CountPlacement.Strip226

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip226

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(71/64),
   [],
   [⟨3, (113/420), (808289428755197/3000000000000000), 0, (537748109/5000000000), (687320689/400000000), (-10414471437759850000000/17183017221119955919583), 3⟩],
   [⟨3, (113/420), (808289428755197/3000000000000000), (1/4), (27471397/78125000), (687320689/400000000), (-7914471437759850000000/17183017221119955919583), 3⟩],
   (-9362815820951754424242933951573000150000000/6489373975746430064357589331256726877633673)⟩

theorem checked5 : input5.check 15 strip226Cell5 strip226Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(53/64),
   [(5/4)],
   [⟨4, (113/420), (227/840), (-3/4), (-1387068113/2000000000), (4299812501/2500000000), (-11250000000000000000000/24078950002796005060499), 3⟩],
   [⟨4, (113/420), (227/840), (-1/2), (-4579721421/10000000000), (4299812501/2500000000), (-7750000000000000000000/24078950002796005060499), 2⟩],
   (-1180798094443998119949976628933917209/1203510219124325063992000000000000000)⟩

theorem checked6 : input6.check 15 strip226Cell6 strip226Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(53/64),
   [(5/4)],
   [⟨4, (113/420), (227/840), (-1/2), (-4579721421/10000000000), (4299812501/2500000000), (-7750000000000000000000/24078950002796005060499), 2⟩],
   [⟨4, (113/420), (227/840), (-1/4), (-2111482273/10000000000), (4299812501/2500000000), (-4250000000000000000000/24078950002796005060499), 2⟩],
   (-92103637212147657112614171/132386124103675757039120000)⟩

theorem checked7 : input7.check 15 strip226Cell7 strip226Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip226Box1.domain 15)
  | 5 => some ⟨strip226Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip226Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip226Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip226Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip226
