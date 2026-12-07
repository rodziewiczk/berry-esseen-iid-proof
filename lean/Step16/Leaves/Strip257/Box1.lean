module

public import Step16.CountPlacement.Strip257

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip257

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(53/64),
   [(5/4)],
   [⟨5, (257/840), (43/140), (-1/2), (-961219527/2000000000), (2306545699/1250000000), (-7250000000/32291639779), 2⟩],
   [⟨5, (257/840), (43/140), (-1/4), (-568758207/2500000000), (2306545699/1250000000), (-2875000000/32291639779), 2⟩],
   (-2085269214351495220070976823102678163677/7879336963912224895961250000000000000000)⟩

theorem checked5 : input5.check 16 strip257Cell5 strip257Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (257/840), (43/140), (-1/4), (-568758207/2500000000), (2306545699/1250000000), (-2875000000/32291639779), 2⟩],
   [⟨5, (257/840), (43/140), 0, (143273801/5000000000), (2306545699/1250000000), (3000000000000000000000/64583279572016145819893), 2⟩],
   (4468240000000/20922293547383)⟩

theorem checked6 : input6.check 16 strip257Cell6 strip257Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (257/840), (43/140), 0, (143273801/5000000000), (2306545699/1250000000), (3000000000000000000000/64583279572016145819893), 2⟩],
   [⟨5, (257/840), (43/140), (1/8), (312726131/2000000000), (2306545699/1250000000), (7375000000000000000000/64583279572016145819893), 2⟩],
   (101537868681802632471/287681536276516250000)⟩

theorem checked7 : input7.check 16 strip257Cell7 strip257Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip257Box1.domain 16)
  | 5 => some ⟨strip257Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip257Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip257Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip257Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip257
