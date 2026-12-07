module

public import BerryEsseen.Certificates.FiniteAcqInitFast

@[expose] public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

def suppTbl : List (Nat × SInt × SInt) := [
  (56, ⟨false, 58040109272333525⟩, ⟨false, 124481121239282713⟩),
  (60, ⟨false, 49030749289052974⟩, ⟨false, 102155805528970159⟩),
  (64, ⟨false, 41628780211946551⟩, ⟨false, 77133581980827410⟩),
  (68, ⟨false, 45645959679995862⟩, ⟨false, 55899493460230886⟩),
  (72, ⟨false, 72764738839248708⟩, ⟨false, 50190883271253641⟩),
  (76, ⟨false, 120031211442536118⟩, ⟨false, 63092388256860545⟩),
  (80, ⟨false, 181282977642436172⟩, ⟨false, 87450916497659798⟩),
  (84, ⟨false, 253783075164344682⟩, ⟨false, 118648675353145022⟩),
  (88, ⟨false, 336896083977403044⟩, ⟨false, 155278252094512765⟩),
  (92, ⟨false, 430437095175772525⟩, ⟨false, 196907162233672958⟩),
  (96, ⟨false, 534553654420898114⟩, ⟨false, 243447139629672380⟩)
]

private theorem checkSupportBandTable_cons {m nLo nHi H0 : Nat}
    {r : Nat × SInt × SInt} {rs : List (Nat × SInt × SInt)}
    (h1 : checkSupportBandTable m nLo nHi H0 [r] = true)
    (h2 : checkSupportBandTable m nLo nHi H0 rs = true) :
    checkSupportBandTable m nLo nHi H0 (r :: rs) = true := by
  simp only [checkSupportBandTable, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h1 h2 ⊢
  exact ⟨h1.1, ⟨h1.2, h2.2⟩⟩

private theorem suppTbl_nil_ok : checkSupportBandTable 10 12 12 25 [] = true := by
  decide

private theorem suppTbl_r0_ok :
    checkSupportBandTable 10 12 12 25 [(56, ⟨false, 58040109272333525⟩, ⟨false, 124481121239282713⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r1_ok :
    checkSupportBandTable 10 12 12 25 [(60, ⟨false, 49030749289052974⟩, ⟨false, 102155805528970159⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r2_ok :
    checkSupportBandTable 10 12 12 25 [(64, ⟨false, 41628780211946551⟩, ⟨false, 77133581980827410⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r3_ok :
    checkSupportBandTable 10 12 12 25 [(68, ⟨false, 45645959679995862⟩, ⟨false, 55899493460230886⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r4_ok :
    checkSupportBandTable 10 12 12 25 [(72, ⟨false, 72764738839248708⟩, ⟨false, 50190883271253641⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r5_ok :
    checkSupportBandTable 10 12 12 25 [(76, ⟨false, 120031211442536118⟩, ⟨false, 63092388256860545⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r6_ok :
    checkSupportBandTable 10 12 12 25 [(80, ⟨false, 181282977642436172⟩, ⟨false, 87450916497659798⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r7_ok :
    checkSupportBandTable 10 12 12 25 [(84, ⟨false, 253783075164344682⟩, ⟨false, 118648675353145022⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r8_ok :
    checkSupportBandTable 10 12 12 25 [(88, ⟨false, 336896083977403044⟩, ⟨false, 155278252094512765⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r9_ok :
    checkSupportBandTable 10 12 12 25 [(92, ⟨false, 430437095175772525⟩, ⟨false, 196907162233672958⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r10_ok :
    checkSupportBandTable 10 12 12 25 [(96, ⟨false, 534553654420898114⟩, ⟨false, 243447139629672380⟩)] = true := by
  prawitz_kernel_rfl

theorem suppTbl_ok : checkSupportBandTable 10 12 12 25 suppTbl = true :=
  (checkSupportBandTable_cons suppTbl_r0_ok (checkSupportBandTable_cons suppTbl_r1_ok (checkSupportBandTable_cons suppTbl_r2_ok (checkSupportBandTable_cons suppTbl_r3_ok (checkSupportBandTable_cons suppTbl_r4_ok (checkSupportBandTable_cons suppTbl_r5_ok (checkSupportBandTable_cons suppTbl_r6_ok (checkSupportBandTable_cons suppTbl_r7_ok (checkSupportBandTable_cons suppTbl_r8_ok (checkSupportBandTable_cons suppTbl_r9_ok (checkSupportBandTable_cons suppTbl_r10_ok suppTbl_nil_ok)))))))))))

theorem scale_ok : checkScaleBoundsBandNat 12 12 ⟨208893187147, 200000000000⟩ ⟨1679561441, 50000000000⟩ = true := by
  prawitz_kernel_rfl

end BerryEsseen.Data.Finite12To14.Floor12

end
