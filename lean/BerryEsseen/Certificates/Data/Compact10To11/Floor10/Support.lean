module

public import BerryEsseen.Certificates.DirectPanel10To11Fast

public section

namespace BerryEsseen.Data.Compact10To11.Floor10

open BerryEsseen.FiniteAcq

@[expose] def cRay : URat := ⟨4097, 10000⟩
@[expose] def S_scale : URat := ⟨1054093, 1000000⟩
@[expose] def e_scale : URat := ⟨409256, 10000000⟩
@[expose] def q_excess : URat := ⟨0, 1⟩

@[expose] def suppTbl : List (Nat × SInt × SInt) := [
  (52, ⟨false, 67938697750552433⟩, ⟨false, 145446756038725540⟩),
  (56, ⟨false, 60716811304562175⟩, ⟨false, 128130845948285878⟩),
  (60, ⟨false, 52309307795647136⟩, ⟨false, 106428835323283891⟩),
  (64, ⟨false, 46290839448136960⟩, ⟨false, 82466550236716941⟩),
  (68, ⟨false, 52194697675139941⟩, ⟨false, 62644037632897173⟩),
  (72, ⟨false, 79883333388261917⟩, ⟨false, 57225415692155157⟩),
  (76, ⟨false, 126926026412770663⟩, ⟨false, 69237823418753491⟩),
  (80, ⟨false, 187965673332049214⟩, ⟨false, 92875905297903260⟩),
  (84, ⟨false, 260508115553065346⟩, ⟨false, 123873187536824079⟩),
  (88, ⟨false, 343629212623632246⟩, ⟨false, 160358537098202611⟩),
  (92, ⟨false, 437267547626319393⟩, ⟨false, 202050802785496951⟩)
]

private theorem checkSupportBandTable_cons {m nLo nHi H0 : Nat}
    {r : Nat × SInt × SInt} {rs : List (Nat × SInt × SInt)}
    (h1 : checkSupportBandTable m nLo nHi H0 [r] = true)
    (h2 : checkSupportBandTable m nLo nHi H0 rs = true) :
    checkSupportBandTable m nLo nHi H0 (r :: rs) = true := by
  simp only [checkSupportBandTable, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h1 h2 ⊢
  exact ⟨h1.1, ⟨h1.2, h2.2⟩⟩

private theorem suppTbl_nil_ok : checkSupportBandTable 8 10 10 30 [] = true := by
  decide

private theorem suppTbl_r0_ok :
    checkSupportBandTable 8 10 10 30 [(52, ⟨false, 67938697750552433⟩, ⟨false, 145446756038725540⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r1_ok :
    checkSupportBandTable 8 10 10 30 [(56, ⟨false, 60716811304562175⟩, ⟨false, 128130845948285878⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r2_ok :
    checkSupportBandTable 8 10 10 30 [(60, ⟨false, 52309307795647136⟩, ⟨false, 106428835323283891⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r3_ok :
    checkSupportBandTable 8 10 10 30 [(64, ⟨false, 46290839448136960⟩, ⟨false, 82466550236716941⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r4_ok :
    checkSupportBandTable 8 10 10 30 [(68, ⟨false, 52194697675139941⟩, ⟨false, 62644037632897173⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r5_ok :
    checkSupportBandTable 8 10 10 30 [(72, ⟨false, 79883333388261917⟩, ⟨false, 57225415692155157⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r6_ok :
    checkSupportBandTable 8 10 10 30 [(76, ⟨false, 126926026412770663⟩, ⟨false, 69237823418753491⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r7_ok :
    checkSupportBandTable 8 10 10 30 [(80, ⟨false, 187965673332049214⟩, ⟨false, 92875905297903260⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r8_ok :
    checkSupportBandTable 8 10 10 30 [(84, ⟨false, 260508115553065346⟩, ⟨false, 123873187536824079⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r9_ok :
    checkSupportBandTable 8 10 10 30 [(88, ⟨false, 343629212623632246⟩, ⟨false, 160358537098202611⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r10_ok :
    checkSupportBandTable 8 10 10 30 [(92, ⟨false, 437267547626319393⟩, ⟨false, 202050802785496951⟩)] = true := by
  prawitz_kernel_rfl

theorem suppTbl_ok : checkSupportBandTable 8 10 10 30 suppTbl = true :=
  (checkSupportBandTable_cons suppTbl_r0_ok (checkSupportBandTable_cons suppTbl_r1_ok (checkSupportBandTable_cons suppTbl_r2_ok (checkSupportBandTable_cons suppTbl_r3_ok (checkSupportBandTable_cons suppTbl_r4_ok (checkSupportBandTable_cons suppTbl_r5_ok (checkSupportBandTable_cons suppTbl_r6_ok (checkSupportBandTable_cons suppTbl_r7_ok (checkSupportBandTable_cons suppTbl_r8_ok (checkSupportBandTable_cons suppTbl_r9_ok (checkSupportBandTable_cons suppTbl_r10_ok suppTbl_nil_ok)))))))))))

theorem scale_ok : checkScaleBoundsBandNat 10 10 S_scale e_scale = true := by
  prawitz_kernel_rfl

end BerryEsseen.Data.Compact10To11.Floor10

end
