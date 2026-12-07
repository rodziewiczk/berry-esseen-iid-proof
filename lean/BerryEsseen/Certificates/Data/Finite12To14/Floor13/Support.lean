module

public import BerryEsseen.Certificates.FiniteAcqInitFast

@[expose] public section

namespace BerryEsseen.Data.Finite12To14.Floor13

open BerryEsseen.FiniteAcq

def suppTbl : List (Nat × SInt × SInt) := [
  (56, ⟨false, 57775313815438583⟩, ⟨false, 123827700039627641⟩),
  (60, ⟨false, 48548774972871399⟩, ⟨false, 101292544470569285⟩),
  (64, ⟨false, 40617017091729279⟩, ⟨false, 75860440475074300⟩),
  (68, ⟨false, 43857662034397082⟩, ⟨false, 54058388844136536⟩),
  (72, ⟨false, 70768300993691376⟩, ⟨false, 48270252432065583⟩),
  (76, ⟨false, 118221636646170108⟩, ⟨false, 61616480787289692⟩),
  (80, ⟨false, 179596496068723620⟩, ⟨false, 86249135698551321⟩),
  (84, ⟨false, 252155884838821489⟩, ⟨false, 117604188893249079⟩),
  (88, ⟨false, 335262243759781668⟩, ⟨false, 154304586861454219⟩),
  (92, ⟨false, 428803228279099844⟩, ⟨false, 195945010624467736⟩),
  (96, ⟨false, 532920138647751940⟩, ⟨false, 242448099776055059⟩)
]

private theorem checkSupportBandTable_cons {m nLo nHi H0 : Nat}
    {r : Nat × SInt × SInt} {rs : List (Nat × SInt × SInt)}
    (h1 : checkSupportBandTable m nLo nHi H0 [r] = true)
    (h2 : checkSupportBandTable m nLo nHi H0 rs = true) :
    checkSupportBandTable m nLo nHi H0 (r :: rs) = true := by
  simp only [checkSupportBandTable, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h1 h2 ⊢
  exact ⟨h1.1, ⟨h1.2, h2.2⟩⟩

private theorem suppTbl_nil_ok : checkSupportBandTable 10 13 13 25 [] = true := by
  decide

private theorem suppTbl_r0_ok :
    checkSupportBandTable 10 13 13 25 [(56, ⟨false, 57775313815438583⟩, ⟨false, 123827700039627641⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r1_ok :
    checkSupportBandTable 10 13 13 25 [(60, ⟨false, 48548774972871399⟩, ⟨false, 101292544470569285⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r2_ok :
    checkSupportBandTable 10 13 13 25 [(64, ⟨false, 40617017091729279⟩, ⟨false, 75860440475074300⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r3_ok :
    checkSupportBandTable 10 13 13 25 [(68, ⟨false, 43857662034397082⟩, ⟨false, 54058388844136536⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r4_ok :
    checkSupportBandTable 10 13 13 25 [(72, ⟨false, 70768300993691376⟩, ⟨false, 48270252432065583⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r5_ok :
    checkSupportBandTable 10 13 13 25 [(76, ⟨false, 118221636646170108⟩, ⟨false, 61616480787289692⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r6_ok :
    checkSupportBandTable 10 13 13 25 [(80, ⟨false, 179596496068723620⟩, ⟨false, 86249135698551321⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r7_ok :
    checkSupportBandTable 10 13 13 25 [(84, ⟨false, 252155884838821489⟩, ⟨false, 117604188893249079⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r8_ok :
    checkSupportBandTable 10 13 13 25 [(88, ⟨false, 335262243759781668⟩, ⟨false, 154304586861454219⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r9_ok :
    checkSupportBandTable 10 13 13 25 [(92, ⟨false, 428803228279099844⟩, ⟨false, 195945010624467736⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r10_ok :
    checkSupportBandTable 10 13 13 25 [(96, ⟨false, 532920138647751940⟩, ⟨false, 242448099776055059⟩)] = true := by
  prawitz_kernel_rfl

theorem suppTbl_ok : checkSupportBandTable 10 13 13 25 suppTbl = true :=
  (checkSupportBandTable_cons suppTbl_r0_ok (checkSupportBandTable_cons suppTbl_r1_ok (checkSupportBandTable_cons suppTbl_r2_ok (checkSupportBandTable_cons suppTbl_r3_ok (checkSupportBandTable_cons suppTbl_r4_ok (checkSupportBandTable_cons suppTbl_r5_ok (checkSupportBandTable_cons suppTbl_r6_ok (checkSupportBandTable_cons suppTbl_r7_ok (checkSupportBandTable_cons suppTbl_r8_ok (checkSupportBandTable_cons suppTbl_r9_ok (checkSupportBandTable_cons suppTbl_r10_ok suppTbl_nil_ok)))))))))))

theorem scale_ok : checkScaleBoundsBandNat 13 13 ⟨520416499867, 500000000000⟩ ⟨15414498271, 500000000000⟩ = true := by
  prawitz_kernel_rfl

end BerryEsseen.Data.Finite12To14.Floor13

end
