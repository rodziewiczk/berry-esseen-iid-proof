module

public import BerryEsseen.Certificates.FiniteAcqInitFast

@[expose] public section

namespace BerryEsseen.Data.Finite12To14.Floor14

open BerryEsseen.FiniteAcq

def suppTbl : List (Nat × SInt × SInt) := [
  (56, ⟨false, 57556484163854779⟩, ⟨false, 123282154073458513⟩),
  (60, ⟨false, 48158736940182132⟩, ⟨false, 100564651640220779⟩),
  (64, ⟨false, 39773524912474041⟩, ⟨false, 74780676422716508⟩),
  (68, ⟨false, 42287798188248663⟩, ⟨false, 52436371748594130⟩),
  (72, ⟨false, 69047239593081926⟩, ⟨false, 46587191396032586⟩),
  (76, ⟨false, 116676097321033456⟩, ⟨false, 60352840157978436⟩),
  (80, ⟨false, 178151945148334705⟩, ⟨false, 85251617513615097⟩),
  (84, ⟨false, 250767252413928732⟩, ⟨false, 116747077586921965⟩),
  (88, ⟨false, 333872064739749889⟩, ⟨false, 153491935074319101⟩),
  (92, ⟨false, 427412927453744363⟩, ⟨false, 195124523444348108⟩),
  (96, ⟨false, 531530035461785521⟩, ⟨false, 241669346107946521⟩)
]

private theorem checkSupportBandTable_cons {m nLo nHi H0 : Nat}
    {r : Nat × SInt × SInt} {rs : List (Nat × SInt × SInt)}
    (h1 : checkSupportBandTable m nLo nHi H0 [r] = true)
    (h2 : checkSupportBandTable m nLo nHi H0 rs = true) :
    checkSupportBandTable m nLo nHi H0 (r :: rs) = true := by
  simp only [checkSupportBandTable, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h1 h2 ⊢
  exact ⟨h1.1, ⟨h1.2, h2.2⟩⟩

private theorem suppTbl_nil_ok : checkSupportBandTable 10 14 14 25 [] = true := by
  decide

private theorem suppTbl_r0_ok :
    checkSupportBandTable 10 14 14 25 [(56, ⟨false, 57556484163854779⟩, ⟨false, 123282154073458513⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r1_ok :
    checkSupportBandTable 10 14 14 25 [(60, ⟨false, 48158736940182132⟩, ⟨false, 100564651640220779⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r2_ok :
    checkSupportBandTable 10 14 14 25 [(64, ⟨false, 39773524912474041⟩, ⟨false, 74780676422716508⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r3_ok :
    checkSupportBandTable 10 14 14 25 [(68, ⟨false, 42287798188248663⟩, ⟨false, 52436371748594130⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r4_ok :
    checkSupportBandTable 10 14 14 25 [(72, ⟨false, 69047239593081926⟩, ⟨false, 46587191396032586⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r5_ok :
    checkSupportBandTable 10 14 14 25 [(76, ⟨false, 116676097321033456⟩, ⟨false, 60352840157978436⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r6_ok :
    checkSupportBandTable 10 14 14 25 [(80, ⟨false, 178151945148334705⟩, ⟨false, 85251617513615097⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r7_ok :
    checkSupportBandTable 10 14 14 25 [(84, ⟨false, 250767252413928732⟩, ⟨false, 116747077586921965⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r8_ok :
    checkSupportBandTable 10 14 14 25 [(88, ⟨false, 333872064739749889⟩, ⟨false, 153491935074319101⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r9_ok :
    checkSupportBandTable 10 14 14 25 [(92, ⟨false, 427412927453744363⟩, ⟨false, 195124523444348108⟩)] = true := by
  prawitz_kernel_rfl

private theorem suppTbl_r10_ok :
    checkSupportBandTable 10 14 14 25 [(96, ⟨false, 531530035461785521⟩, ⟨false, 241669346107946521⟩)] = true := by
  prawitz_kernel_rfl

theorem suppTbl_ok : checkSupportBandTable 10 14 14 25 suppTbl = true :=
  (checkSupportBandTable_cons suppTbl_r0_ok (checkSupportBandTable_cons suppTbl_r1_ok (checkSupportBandTable_cons suppTbl_r2_ok (checkSupportBandTable_cons suppTbl_r3_ok (checkSupportBandTable_cons suppTbl_r4_ok (checkSupportBandTable_cons suppTbl_r5_ok (checkSupportBandTable_cons suppTbl_r6_ok (checkSupportBandTable_cons suppTbl_r7_ok (checkSupportBandTable_cons suppTbl_r8_ok (checkSupportBandTable_cons suppTbl_r9_ok (checkSupportBandTable_cons suppTbl_r10_ok suppTbl_nil_ok)))))))))))

theorem scale_ok : checkScaleBoundsBandNat 14 14 ⟨518874521663, 500000000000⟩ ⟨7121651641, 250000000000⟩ = true := by
  prawitz_kernel_rfl

end BerryEsseen.Data.Finite12To14.Floor14

end
