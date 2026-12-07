module

public import Seventeen.CountPlacement.Strip233

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip233

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨5, (233/840), (39/140), (-3/4), (-3572792199/5000000000), (3696744293/2000000000), (-17000000000000000000000/64693025120111721020611), 2⟩],
   [⟨5, (233/840), (39/140), (-1/2), (-4577400921/10000000000), (3696744293/2000000000), (-750000000000000000000/5881184101828338274601), 2⟩],
   (-248370937405676944730624525812576393997/581198606654074379949000000000000000000)⟩

theorem checked5 : input5.check 17 strip233Cell5 strip233Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (233/840), (39/140), (-1/2), (-4577400921/10000000000), (3696744293/2000000000), (-750000000000000000000/5881184101828338274601), 2⟩],
   [⟨5, (233/840), (39/140), (-1/4), (-1964604993/10000000000), (3696744293/2000000000), (500000000000000000000/64693025134558281073557), 2⟩],
   (462782000000/6030430726787)⟩

theorem checked6 : input6.check 17 strip233Cell6 strip233Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (233/840), (39/140), (-1/4), (-1964604993/10000000000), (3696744293/2000000000), (500000000000000000000/64693025134558281073557), 2⟩],
   [⟨5, (233/840), (39/140), 0, (161103871/2500000000), (3696744293/2000000000), (9250000000000000000000/64693025134558281073557), 2⟩],
   (13146625934893713339/37690192042418750000)⟩

theorem checked7 : input7.check 17 strip233Cell7 strip233Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip233Box1.domain 17)
  | 5 => some ⟨strip233Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip233Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip233Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip233Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip233
