module

public import BerryEsseen.Certificates.DirectPanel10To11Fast

public section

namespace BerryEsseen.Data.Compact10To11.Floor11

open BerryEsseen.FiniteAcq

@[expose] def cRay : URat := ⟨4097, 10000⟩
@[expose] def S_scale : URat := ⟨1048809, 1000000⟩
@[expose] def e_scale : URat := ⟨372678, 10000000⟩
@[expose] def q_excess : URat := ⟨0, 1⟩

@[expose] def suppTbl : List (Nat × SInt × SInt) := [
  (52, ⟨false, 67745349670777094⟩, ⟨false, 144658967654406637⟩),
  (56, ⟨false, 60327432903072014⟩, ⟨false, 127213537057735075⟩),
  (60, ⟨false, 51638975312883564⟩, ⟨false, 105221657122893480⟩),
  (64, ⟨false, 44898556423941693⟩, ⟨false, 80733700146752189⟩),
  (68, ⟨false, 49822722077222426⟩, ⟨false, 60168244294883380⟩),
  (72, ⟨false, 77219128897662615⟩, ⟨false, 54626630086626727⟩),
  (76, ⟨false, 124414858519933123⟩, ⟨false, 67143431102968475⟩),
  (80, ⟨false, 185627593229033591⟩, ⟨false, 91198076054166790⟩),
  (84, ⟨false, 258194395907579368⟩, ⟨false, 122365539610997617⟩),
  (88, ⟨false, 341335175484099045⟩, ⟨false, 158968303895079898⟩),
  (92, ⟨false, 434957981463679954⟩, ⟨false, 200665476412787151⟩)
]

private theorem checkSupportBandTable_cons {m nLo nHi H0 : Nat}
    {r : Nat × SInt × SInt} {rs : List (Nat × SInt × SInt)}
    (h1 : checkSupportBandTable m nLo nHi H0 [r] = true)
    (h2 : checkSupportBandTable m nLo nHi H0 rs = true) :
    checkSupportBandTable m nLo nHi H0 (r :: rs) = true := by
  simp only [checkSupportBandTable, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h1 h2 ⊢
  exact ⟨h1.1, ⟨h1.2, h2.2⟩⟩

private theorem suppTbl_nil_ok : checkSupportBandTable 8 11 11 30 [] = true := by
  decide

private theorem suppTbl_r0_ok :
    checkSupportBandTable 8 11 11 30 [(52, ⟨false, 67745349670777094⟩, ⟨false, 144658967654406637⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r1_ok :
    checkSupportBandTable 8 11 11 30 [(56, ⟨false, 60327432903072014⟩, ⟨false, 127213537057735075⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r2_ok :
    checkSupportBandTable 8 11 11 30 [(60, ⟨false, 51638975312883564⟩, ⟨false, 105221657122893480⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r3_ok :
    checkSupportBandTable 8 11 11 30 [(64, ⟨false, 44898556423941693⟩, ⟨false, 80733700146752189⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r4_ok :
    checkSupportBandTable 8 11 11 30 [(68, ⟨false, 49822722077222426⟩, ⟨false, 60168244294883380⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r5_ok :
    checkSupportBandTable 8 11 11 30 [(72, ⟨false, 77219128897662615⟩, ⟨false, 54626630086626727⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r6_ok :
    checkSupportBandTable 8 11 11 30 [(76, ⟨false, 124414858519933123⟩, ⟨false, 67143431102968475⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r7_ok :
    checkSupportBandTable 8 11 11 30 [(80, ⟨false, 185627593229033591⟩, ⟨false, 91198076054166790⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r8_ok :
    checkSupportBandTable 8 11 11 30 [(84, ⟨false, 258194395907579368⟩, ⟨false, 122365539610997617⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r9_ok :
    checkSupportBandTable 8 11 11 30 [(88, ⟨false, 341335175484099045⟩, ⟨false, 158968303895079898⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r10_ok :
    checkSupportBandTable 8 11 11 30 [(92, ⟨false, 434957981463679954⟩, ⟨false, 200665476412787151⟩)] = true := by
  prawitz_kernel_rfl

theorem suppTbl_ok : checkSupportBandTable 8 11 11 30 suppTbl = true :=
  (checkSupportBandTable_cons suppTbl_r0_ok (checkSupportBandTable_cons suppTbl_r1_ok (checkSupportBandTable_cons suppTbl_r2_ok (checkSupportBandTable_cons suppTbl_r3_ok (checkSupportBandTable_cons suppTbl_r4_ok (checkSupportBandTable_cons suppTbl_r5_ok (checkSupportBandTable_cons suppTbl_r6_ok (checkSupportBandTable_cons suppTbl_r7_ok (checkSupportBandTable_cons suppTbl_r8_ok (checkSupportBandTable_cons suppTbl_r9_ok (checkSupportBandTable_cons suppTbl_r10_ok suppTbl_nil_ok)))))))))))

theorem scale_ok : checkScaleBoundsBandNat 11 11 S_scale e_scale = true := by
  prawitz_kernel_rfl

end BerryEsseen.Data.Compact10To11.Floor11

end
