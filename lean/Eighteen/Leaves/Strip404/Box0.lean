module

public import Eighteen.CountPlacement.Strip404

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip404

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨8, (101/210), (809/1680), 0, 0, (21198752731/10000000000), (-2921875000000000000000/9274454319324980060793), 2⟩, ⟨8, (809/1680), (27/56), 0, 0, (21199670291/10000000000), (-47500000000000000000000/148397692030207988365431), 2⟩],
   [⟨8, (101/210), (27/56), (1/2), (1284812263/2500000000), (21199670291/10000000000), (-12500000000000000000000/148397692030207988365431), 2⟩],
   (-55302408759145657376633261200616919069/222622619393373153160000000000000000000)⟩

theorem checked0 : input0.check 18 strip404Cell0 strip404Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨9, (101/210), (27/56), (-1/2), (-626039193/1250000000), (21199670291/10000000000), (-12500000000000000000000/148397692030207988365431), 2⟩],
   [⟨9, (101/210), (27/56), 0, (58295457/5000000000), (21199670291/10000000000), (8789062500000000000/57967848460914629237), 2⟩],
   (85519197625800141/199854822560000000)⟩

theorem checked1 : input1.check 18 strip404Cell1 strip404Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip404Box0.domain 18)
  | 0 => some ⟨strip404Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip404Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip404Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip404
