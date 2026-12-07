module

public import Seventeen.CountPlacement.Strip225

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip225

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (15/56), (451/1680), (-13/16), (-3795007957/5000000000), (4567929579/2500000000), (-39500000000000000000000/191853042306761960751627), 2⟩],
   [⟨5, (15/56), (451/1680), (-3/4), (-1731936559/2500000000), (4567929579/2500000000), (-32937500000000000000000/191853042306761960751627), 2⟩],
   (-18728421540564189354409935897314031/29821704204238606460571289062500000)⟩

theorem checked4 : input4.check 17 strip225Cell4 strip225Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (451/1680), (113/420), (-13/16), (-3798466091/5000000000), (18284520671/10000000000), (-7375000000000000000000/34906812186694833428463), 2⟩],
   [⟨5, (451/1680), (113/420), (-3/4), (-6936694783/10000000000), (18284520671/10000000000), (-68000000000000000000000/383974934053643167713093), 2⟩],
   (-5712793449733963839179890199327735259/8820452075281640513242187500000000000)⟩

theorem checked5 : input5.check 17 strip225Cell5 strip225Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (15/56), (113/420), (-3/4), (-704365357/1000000000), (18284520671/10000000000), (-68000000000000000000000/383974934053643167713093), 2⟩],
   [⟨5, (15/56), (113/420), (-1/2), (-4366651687/10000000000), (18284520671/10000000000), (-15500000000000000000000/383974934053643167713093), 2⟩],
   (-1853753514375000/16702683122065981)⟩

theorem checked6 : input6.check 17 strip225Cell6 strip225Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(3/4),
   [(7/4)],
   [⟨5, (15/56), (113/420), (-1/2), (-4366651687/10000000000), (18284520671/10000000000), (-15500000000000000000000/383974934053643167713093), 2⟩],
   [⟨5, (15/56), (113/420), 0, (979167041/10000000000), (18284520671/10000000000), (895000000000000000000/3839749341403215134517), 3⟩],
   (1252100969994357931/3546201642519531250)⟩

theorem checked7 : input7.check 17 strip225Cell7 strip225Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip225Box1.domain 17)
  | 4 => some ⟨strip225Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip225Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip225Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip225Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip225Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip225
