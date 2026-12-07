module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor14.InitB0Defs

public section

namespace BerryEsseen.Data.Finite12To14.Floor14

open BerryEsseen.FiniteAcq

@[expose] def st_B0_0_t0 : FiniteInitTree4 :=
  (.split 2 ⟨true, 11, 20⟩ .leafEmpty (.split 2 ⟨true, 11, 40⟩ (.split 2 ⟨true, 33, 80⟩ (.split 1 ⟨true, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨true, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk) .leafOk)) (.split 2 ⟨true, 11, 80⟩ .leafOk .leafOk)))

private theorem st_B0_0_ok0 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 none none hcS_B0 ⟨false, 1839989879771866713⟩ ⟨false, 1950254773657788484⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_0_t0 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_0_t1 : FiniteInitTree4 :=
  (.split 2 ⟨true, 11, 20⟩ .leafEmpty (.split 2 ⟨true, 11, 40⟩ .leafEmpty (.split 2 ⟨true, 11, 80⟩ .leafEmpty (.split 1 ⟨false, 253257, 2000000⟩ .leafOk .leafEmpty))))

private theorem st_B0_0_ok1 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 none none hcS_B0 ⟨false, 1839989879771866713⟩ ⟨false, 1950254773657788484⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_0_t1 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_0_t2 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_B0_0_t0 st_B0_0_t1

private theorem st_B0_0_ok2 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 none none hcS_B0 ⟨false, 1839989879771866713⟩ ⟨false, 1950254773657788484⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_0_t2 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_0_ok0 st_B0_0_ok1

@[expose] def st_B0_0_t3 : FiniteInitTree4 :=
  (.split 2 ⟨false, 11, 20⟩ (.split 2 ⟨false, 11, 40⟩ .leafOk .leafEmpty) .leafEmpty)

private theorem st_B0_0_ok3 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 none none hcS_B0 ⟨false, 1839989879771866713⟩ ⟨false, 1950254773657788484⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_0_t3 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_0_t4 : FiniteInitTree4 :=
  (.split 2 ⟨false, 11, 80⟩ (.split 1 ⟨false, 253257, 2000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 2000000⟩ .leafOk (.split 0 ⟨false, 21, 20⟩ (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 33, 160⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨false, 33, 160⟩ .leafEmpty .leafOk) (.split 2 ⟨false, 33, 160⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafOk .leafEmpty))))))

private theorem st_B0_0_ok4 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 none none hcS_B0 ⟨false, 1839989879771866713⟩ ⟨false, 1950254773657788484⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_0_t4 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_0_t5 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 2000000⟩ .leafOk (.split 0 ⟨false, 21, 20⟩ (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 11, 32⟩ .leafOk .leafOk)) (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨false, 11, 32⟩ .leafOk .leafOk) (.split 2 ⟨false, 11, 32⟩ .leafOk .leafOk))))

private theorem st_B0_0_ok5 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 none none hcS_B0 ⟨false, 1839989879771866713⟩ ⟨false, 1950254773657788484⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_0_t5 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_0_t6 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 2000000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafOk (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨false, 77, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 77, 160⟩ .leafOk .leafOk))))

private theorem st_B0_0_ok6 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 none none hcS_B0 ⟨false, 1839989879771866713⟩ ⟨false, 1950254773657788484⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_0_t6 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_0_t7 : FiniteInitTree4 := .split 2 ⟨false, 33, 80⟩ st_B0_0_t5 st_B0_0_t6

private theorem st_B0_0_ok7 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 none none hcS_B0 ⟨false, 1839989879771866713⟩ ⟨false, 1950254773657788484⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_0_t7 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_0_ok5 st_B0_0_ok6

@[expose] def st_B0_0_t8 : FiniteInitTree4 := .split 2 ⟨false, 11, 40⟩ st_B0_0_t4 st_B0_0_t7

private theorem st_B0_0_ok8 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 none none hcS_B0 ⟨false, 1839989879771866713⟩ ⟨false, 1950254773657788484⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_0_t8 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_0_ok4 st_B0_0_ok7

@[expose] def st_B0_0_t9 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_0_ok9 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 none none hcS_B0 ⟨false, 1839989879771866713⟩ ⟨false, 1950254773657788484⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 20⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_0_t9 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_0_t10 : FiniteInitTree4 := .split 2 ⟨false, 11, 20⟩ st_B0_0_t8 st_B0_0_t9

private theorem st_B0_0_ok10 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 none none hcS_B0 ⟨false, 1839989879771866713⟩ ⟨false, 1950254773657788484⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_0_t10 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 20⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_0_ok8 st_B0_0_ok9

@[expose] def st_B0_0_t11 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_B0_0_t3 st_B0_0_t10

private theorem st_B0_0_ok11 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 none none hcS_B0 ⟨false, 1839989879771866713⟩ ⟨false, 1950254773657788484⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_0_t11 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_0_ok3 st_B0_0_ok10

@[expose] def st_B0_0_t12 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ st_B0_0_t2 st_B0_0_t11

private theorem st_B0_0_ok12 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 none none hcS_B0 ⟨false, 1839989879771866713⟩ ⟨false, 1950254773657788484⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_0_t12 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_0_ok2 st_B0_0_ok11

@[expose] def st_B0_0 : FiniteInitStageSpec :=
  { rawIn := none, dIn := none, rawTarget := ⟨79796841, 50000000⟩, dTarget := ⟨169157637, 100000000⟩, tree := st_B0_0_t12 }

private theorem st_B0_0_ok :
    checkInitStage15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 hcS_B0 root_B0 none none st_B0_0 = some ((some ⟨79796841, 50000000⟩), (some ⟨169157637, 100000000⟩)) :=
  checkInitStage15To19_of_tree (by prawitz_kernel_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) st_B0_0_ok12 (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)

@[expose] def st_B0_1_t0 : FiniteInitTree4 :=
  (.split 2 ⟨true, 11, 20⟩ .leafEmpty (.split 2 ⟨true, 11, 40⟩ (.split 2 ⟨true, 33, 80⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 253257, 2000000⟩ .leafOk .leafOk)) (.split 2 ⟨true, 11, 80⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty .leafOk))))

private theorem st_B0_1_ok0 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t0 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_1_t1 : FiniteInitTree4 :=
  (.split 2 ⟨true, 11, 20⟩ .leafEmpty (.split 2 ⟨true, 11, 40⟩ .leafEmpty (.split 2 ⟨true, 11, 80⟩ .leafEmpty (.split 1 ⟨false, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk) .leafEmpty))))

private theorem st_B0_1_ok1 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t1 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_1_t2 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_B0_1_t0 st_B0_1_t1

private theorem st_B0_1_ok2 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t2 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_1_ok0 st_B0_1_ok1

@[expose] def st_B0_1_t3 : FiniteInitTree4 :=
  (.split 2 ⟨false, 11, 20⟩ (.split 2 ⟨false, 11, 40⟩ (.split 2 ⟨false, 11, 80⟩ .leafOk .leafEmpty) .leafEmpty) .leafEmpty)

private theorem st_B0_1_ok3 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t3 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_1_t4 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 2000000⟩ .leafOk .leafEmpty)

private theorem st_B0_1_ok4 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t4 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_1_t5 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 2000000⟩ .leafOk (.split 0 ⟨false, 21, 20⟩ (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 33, 160⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ .leafOk .leafEmpty))) (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨false, 33, 160⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 33, 160⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafOk .leafEmpty)))))

private theorem st_B0_1_ok5 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t5 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_1_t6 : FiniteInitTree4 := .split 2 ⟨false, 11, 80⟩ st_B0_1_t4 st_B0_1_t5

private theorem st_B0_1_ok6 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t6 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_1_ok4 st_B0_1_ok5

@[expose] def st_B0_1_t7 : FiniteInitTree4 :=
  .leafOk

private theorem st_B0_1_ok7 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t7 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_1_t8 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 11, 32⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_1_ok8 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t8 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_1_t9 : FiniteInitTree4 :=
  (.split 2 ⟨false, 11, 32⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafOk (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 116477, 250000⟩ .leafEmpty (.split 2 ⟨false, 121, 320⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty))))))

private theorem st_B0_1_ok9 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_1_t9 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_1_t10 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ .leafOk (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 122159, 250000⟩ .leafEmpty (.split 2 ⟨false, 99, 320⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty)))))

private theorem st_B0_1_ok10 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_1_t10 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_1_t11 : FiniteInitTree4 :=
  .leafOk

private theorem st_B0_1_ok11 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_1_t11 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_1_t12 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) .leafOk) (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_1_ok12 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_1_t12 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_1_t13 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_1_ok13 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_1_t13 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_1_t14 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_1_t12 st_B0_1_t13

private theorem st_B0_1_ok14 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_1_t14 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_1_ok12 st_B0_1_ok13

@[expose] def st_B0_1_t15 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_1_t11 st_B0_1_t14

private theorem st_B0_1_ok15 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_1_t15 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_1_ok11 st_B0_1_ok14

@[expose] def st_B0_1_t16 : FiniteInitTree4 := .split 2 ⟨false, 11, 32⟩ st_B0_1_t10 st_B0_1_t15

private theorem st_B0_1_ok16 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_1_t16 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_1_ok10 st_B0_1_ok15

@[expose] def st_B0_1_t17 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ st_B0_1_t9 st_B0_1_t16

private theorem st_B0_1_ok17 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t17 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_1_ok9 st_B0_1_ok16

@[expose] def st_B0_1_t18 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ st_B0_1_t8 st_B0_1_t17

private theorem st_B0_1_ok18 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t18 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_1_ok8 st_B0_1_ok17

@[expose] def st_B0_1_t19 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ st_B0_1_t7 st_B0_1_t18

private theorem st_B0_1_ok19 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t19 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_1_ok7 st_B0_1_ok18

@[expose] def st_B0_1_t20 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_1_ok20 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t20 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_1_t21 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 77, 160⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty)))

private theorem st_B0_1_ok21 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t21 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_1_t22 : FiniteInitTree4 :=
  (.split 2 ⟨false, 77, 160⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafOk (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 116477, 250000⟩ .leafEmpty (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafOk))))) (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 116477, 250000⟩ .leafEmpty (.split 2 ⟨false, 33, 64⟩ .leafOk .leafOk)))))

private theorem st_B0_1_ok22 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_1_t22 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_1_t23 : FiniteInitTree4 :=
  .leafOk

private theorem st_B0_1_ok23 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_1_t23 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_1_t24 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 143, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 143, 320⟩ .leafOk .leafOk)) (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafOk)) (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty))))

private theorem st_B0_1_ok24 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_1_t24 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_1_t25 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_1_t23 st_B0_1_t24

private theorem st_B0_1_ok25 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_1_t25 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_1_ok23 st_B0_1_ok24

@[expose] def st_B0_1_t26 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 33, 64⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 33, 64⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafOk) .leafOk) (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) .leafOk))))

private theorem st_B0_1_ok26 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_1_t26 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_1_t27 : FiniteInitTree4 := .split 2 ⟨false, 77, 160⟩ st_B0_1_t25 st_B0_1_t26

private theorem st_B0_1_ok27 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_1_t27 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_1_ok25 st_B0_1_ok26

@[expose] def st_B0_1_t28 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ st_B0_1_t22 st_B0_1_t27

private theorem st_B0_1_ok28 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t28 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_1_ok22 st_B0_1_ok27

@[expose] def st_B0_1_t29 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ st_B0_1_t21 st_B0_1_t28

private theorem st_B0_1_ok29 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t29 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_1_ok21 st_B0_1_ok28

@[expose] def st_B0_1_t30 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ st_B0_1_t20 st_B0_1_t29

private theorem st_B0_1_ok30 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t30 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_1_ok20 st_B0_1_ok29

@[expose] def st_B0_1_t31 : FiniteInitTree4 := .split 2 ⟨false, 33, 80⟩ st_B0_1_t19 st_B0_1_t30

private theorem st_B0_1_ok31 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t31 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_1_ok19 st_B0_1_ok30

@[expose] def st_B0_1_t32 : FiniteInitTree4 := .split 2 ⟨false, 11, 40⟩ st_B0_1_t6 st_B0_1_t31

private theorem st_B0_1_ok32 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t32 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_1_ok6 st_B0_1_ok31

@[expose] def st_B0_1_t33 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_1_ok33 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 20⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t33 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_1_t34 : FiniteInitTree4 := .split 2 ⟨false, 11, 20⟩ st_B0_1_t32 st_B0_1_t33

private theorem st_B0_1_ok34 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t34 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 20⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_1_ok32 st_B0_1_ok33

@[expose] def st_B0_1_t35 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_B0_1_t3 st_B0_1_t34

private theorem st_B0_1_ok35 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t35 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_1_ok3 st_B0_1_ok34

@[expose] def st_B0_1_t36 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ st_B0_1_t2 st_B0_1_t35

private theorem st_B0_1_ok36 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1839989879771866713⟩, ⟨false, 1839989879771866714⟩⟩) (some ⟨false, 1950254773657788485⟩) hcS_B0 ⟨false, 1288792658288721312⟩ ⟨false, 1281663498989694597⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_1_t36 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_1_ok2 st_B0_1_ok35

@[expose] def st_B0_1 : FiniteInitStageSpec :=
  { rawIn := (some ⟨79796841, 50000000⟩), dIn := (some ⟨169157637, 100000000⟩), rawTarget := ⟨6986559, 6250000⟩, dTarget := ⟨27791647, 25000000⟩, tree := st_B0_1_t36 }

private theorem st_B0_1_ok :
    checkInitStage15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 hcS_B0 root_B0 (some ⟨79796841, 50000000⟩) (some ⟨169157637, 100000000⟩) st_B0_1 = some ((some ⟨6986559, 6250000⟩), (some ⟨27791647, 25000000⟩)) :=
  checkInitStage15To19_of_tree (by prawitz_kernel_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) st_B0_1_ok36 (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)

@[expose] def st_B0_2_t0 : FiniteInitTree4 :=
  (.split 2 ⟨true, 11, 20⟩ .leafEmpty (.split 2 ⟨true, 11, 40⟩ (.split 2 ⟨true, 33, 80⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 253257, 2000000⟩ .leafOk .leafOk)) (.split 2 ⟨true, 11, 80⟩ (.split 1 ⟨true, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty .leafOk))))

private theorem st_B0_2_ok0 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t0 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t1 : FiniteInitTree4 :=
  (.split 2 ⟨true, 11, 20⟩ .leafEmpty (.split 2 ⟨true, 11, 40⟩ .leafEmpty (.split 2 ⟨true, 11, 80⟩ .leafEmpty (.split 1 ⟨false, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨true, 11, 160⟩ .leafEmpty .leafOk) (.split 2 ⟨true, 11, 160⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨true, 11, 160⟩ .leafEmpty .leafOk) (.split 2 ⟨true, 11, 160⟩ .leafOk .leafOk))) .leafEmpty))))

private theorem st_B0_2_ok1 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t1 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t2 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_B0_2_t0 st_B0_2_t1

private theorem st_B0_2_ok2 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t2 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok0 st_B0_2_ok1

@[expose] def st_B0_2_t3 : FiniteInitTree4 :=
  (.split 2 ⟨false, 11, 20⟩ (.split 2 ⟨false, 11, 40⟩ (.split 2 ⟨false, 11, 80⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty) .leafEmpty)

private theorem st_B0_2_ok3 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t3 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t4 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk) .leafEmpty)

private theorem st_B0_2_ok4 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t4 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t5 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk)

private theorem st_B0_2_ok5 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t5 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t6 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 33, 160⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_2_ok6 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t6 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t7 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨false, 33, 160⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) .leafEmpty)) (.split 2 ⟨false, 33, 160⟩ (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 3 ⟨false, 122159, 250000⟩ .leafOk (.split 2 ⟨false, 11, 64⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) .leafEmpty)))

private theorem st_B0_2_ok7 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t7 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t8 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ st_B0_2_t6 st_B0_2_t7

private theorem st_B0_2_ok8 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t8 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok6 st_B0_2_ok7

@[expose] def st_B0_2_t9 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ st_B0_2_t5 st_B0_2_t8

private theorem st_B0_2_ok9 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t9 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok5 st_B0_2_ok8

@[expose] def st_B0_2_t10 : FiniteInitTree4 := .split 2 ⟨false, 11, 80⟩ st_B0_2_t4 st_B0_2_t9

private theorem st_B0_2_ok10 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t10 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok4 st_B0_2_ok9

@[expose] def st_B0_2_t11 : FiniteInitTree4 :=
  .leafOk

private theorem st_B0_2_ok11 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t11 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t12 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 11, 32⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_2_ok12 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t12 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t13 : FiniteInitTree4 :=
  (.split 2 ⟨false, 11, 32⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafOk (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 116477, 250000⟩ .leafEmpty (.split 2 ⟨false, 121, 320⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty))))))

private theorem st_B0_2_ok13 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_2_t13 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t14 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 122159, 250000⟩ .leafEmpty (.split 2 ⟨false, 99, 320⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty)))))

private theorem st_B0_2_ok14 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_2_t14 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t15 : FiniteInitTree4 :=
  .leafOk

private theorem st_B0_2_ok15 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_2_t15 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t16 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_2_ok16 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_2_t16 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t17 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_2_ok17 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_2_t17 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t18 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_2_t16 st_B0_2_t17

private theorem st_B0_2_ok18 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_2_t18 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok16 st_B0_2_ok17

@[expose] def st_B0_2_t19 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_2_t15 st_B0_2_t18

private theorem st_B0_2_ok19 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_2_t19 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok15 st_B0_2_ok18

@[expose] def st_B0_2_t20 : FiniteInitTree4 := .split 2 ⟨false, 11, 32⟩ st_B0_2_t14 st_B0_2_t19

private theorem st_B0_2_ok20 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_2_t20 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok14 st_B0_2_ok19

@[expose] def st_B0_2_t21 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ st_B0_2_t13 st_B0_2_t20

private theorem st_B0_2_ok21 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t21 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok13 st_B0_2_ok20

@[expose] def st_B0_2_t22 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ st_B0_2_t12 st_B0_2_t21

private theorem st_B0_2_ok22 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t22 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok12 st_B0_2_ok21

@[expose] def st_B0_2_t23 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ st_B0_2_t11 st_B0_2_t22

private theorem st_B0_2_ok23 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t23 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok11 st_B0_2_ok22

@[expose] def st_B0_2_t24 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_2_ok24 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t24 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t25 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 77, 160⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty)))

private theorem st_B0_2_ok25 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t25 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t26 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ .leafOk (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 116477, 250000⟩ .leafEmpty (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 47159, 100000⟩ .leafEmpty (.split 2 ⟨false, 297, 640⟩ .leafOk .leafOk))))))))

private theorem st_B0_2_ok26 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_2_t26 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t27 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 116477, 250000⟩ .leafEmpty (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk))))))

private theorem st_B0_2_ok27 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_2_t27 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t28 : FiniteInitTree4 := .split 2 ⟨false, 77, 160⟩ st_B0_2_t26 st_B0_2_t27

private theorem st_B0_2_ok28 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_2_t28 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok26 st_B0_2_ok27

@[expose] def st_B0_2_t29 : FiniteInitTree4 :=
  .leafOk

private theorem st_B0_2_ok29 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_2_t29 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t30 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_2_ok30 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_2_t30 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t31 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 241477, 500000⟩ .leafEmpty (.split 2 ⟨false, 55, 128⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 55, 128⟩ .leafEmpty .leafOk) (.split 2 ⟨false, 55, 128⟩ .leafEmpty .leafOk))))

private theorem st_B0_2_ok31 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_2_t31 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t32 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk (.split 0 ⟨false, 87, 80⟩ .leafOk (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 297, 640⟩ .leafOk .leafOk) (.split 2 ⟨false, 297, 640⟩ .leafOk .leafOk))))

private theorem st_B0_2_ok32 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_2_t32 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t33 : FiniteInitTree4 := .split 2 ⟨false, 143, 320⟩ st_B0_2_t31 st_B0_2_t32

private theorem st_B0_2_ok33 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_2_t33 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok31 st_B0_2_ok32

@[expose] def st_B0_2_t34 : FiniteInitTree4 :=
  (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty))

private theorem st_B0_2_ok34 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } st_B0_2_t34 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t35 : FiniteInitTree4 := .split 3 ⟨false, 122159, 250000⟩ st_B0_2_t33 st_B0_2_t34

private theorem st_B0_2_ok35 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_2_t35 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok33 st_B0_2_ok34

@[expose] def st_B0_2_t36 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_2_t30 st_B0_2_t35

private theorem st_B0_2_ok36 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_2_t36 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok30 st_B0_2_ok35

@[expose] def st_B0_2_t37 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_2_t29 st_B0_2_t36

private theorem st_B0_2_ok37 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_2_t37 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok29 st_B0_2_ok36

@[expose] def st_B0_2_t38 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_2_ok38 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_2_t38 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t39 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty))

private theorem st_B0_2_ok39 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_2_t39 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t40 : FiniteInitTree4 :=
  (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 319, 640⟩ .leafOk .leafOk) (.split 2 ⟨false, 319, 640⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))

private theorem st_B0_2_ok40 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_2_t40 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t41 : FiniteInitTree4 :=
  (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty))

private theorem st_B0_2_ok41 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } st_B0_2_t41 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t42 : FiniteInitTree4 := .split 3 ⟨false, 122159, 250000⟩ st_B0_2_t40 st_B0_2_t41

private theorem st_B0_2_ok42 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_2_t42 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok40 st_B0_2_ok41

@[expose] def st_B0_2_t43 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_2_t39 st_B0_2_t42

private theorem st_B0_2_ok43 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_2_t43 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok39 st_B0_2_ok42

@[expose] def st_B0_2_t44 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_2_t38 st_B0_2_t43

private theorem st_B0_2_ok44 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_2_t44 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok38 st_B0_2_ok43

@[expose] def st_B0_2_t45 : FiniteInitTree4 := .split 2 ⟨false, 77, 160⟩ st_B0_2_t37 st_B0_2_t44

private theorem st_B0_2_ok45 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_2_t45 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok37 st_B0_2_ok44

@[expose] def st_B0_2_t46 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ st_B0_2_t28 st_B0_2_t45

private theorem st_B0_2_ok46 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t46 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok28 st_B0_2_ok45

@[expose] def st_B0_2_t47 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ st_B0_2_t25 st_B0_2_t46

private theorem st_B0_2_ok47 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t47 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok25 st_B0_2_ok46

@[expose] def st_B0_2_t48 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ st_B0_2_t24 st_B0_2_t47

private theorem st_B0_2_ok48 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t48 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok24 st_B0_2_ok47

@[expose] def st_B0_2_t49 : FiniteInitTree4 := .split 2 ⟨false, 33, 80⟩ st_B0_2_t23 st_B0_2_t48

private theorem st_B0_2_ok49 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t49 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok23 st_B0_2_ok48

@[expose] def st_B0_2_t50 : FiniteInitTree4 := .split 2 ⟨false, 11, 40⟩ st_B0_2_t10 st_B0_2_t49

private theorem st_B0_2_ok50 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t50 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok10 st_B0_2_ok49

@[expose] def st_B0_2_t51 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_2_ok51 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 20⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t51 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_2_t52 : FiniteInitTree4 := .split 2 ⟨false, 11, 20⟩ st_B0_2_t50 st_B0_2_t51

private theorem st_B0_2_ok52 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t52 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 20⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok50 st_B0_2_ok51

@[expose] def st_B0_2_t53 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_B0_2_t3 st_B0_2_t52

private theorem st_B0_2_ok53 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t53 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok3 st_B0_2_ok52

@[expose] def st_B0_2_t54 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ st_B0_2_t2 st_B0_2_t53

private theorem st_B0_2_ok54 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1288792658288721312⟩, ⟨false, 1288792658288721313⟩⟩) (some ⟨false, 1281663498989694598⟩) hcS_B0 ⟨false, 1142631864645671603⟩ ⟨false, 1141635210121799168⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_2_t54 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_2_ok2 st_B0_2_ok53

@[expose] def st_B0_2 : FiniteInitStageSpec :=
  { rawIn := (some ⟨6986559, 6250000⟩), dIn := (some ⟨27791647, 25000000⟩), rawTarget := ⟨24776879, 25000000⟩, dTarget := ⟨9902107, 10000000⟩, tree := st_B0_2_t54 }

private theorem st_B0_2_ok :
    checkInitStage15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 hcS_B0 root_B0 (some ⟨6986559, 6250000⟩) (some ⟨27791647, 25000000⟩) st_B0_2 = some ((some ⟨24776879, 25000000⟩), (some ⟨9902107, 10000000⟩)) :=
  checkInitStage15To19_of_tree (by prawitz_kernel_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) st_B0_2_ok54 (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)

@[expose] def st_B0_3_t0 : FiniteInitTree4 :=
  (.split 2 ⟨true, 11, 20⟩ .leafEmpty (.split 2 ⟨true, 11, 40⟩ (.split 2 ⟨true, 33, 80⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 253257, 2000000⟩ .leafOk .leafOk)) (.split 2 ⟨true, 11, 80⟩ (.split 1 ⟨true, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty .leafOk))))

private theorem st_B0_3_ok0 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t0 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t1 : FiniteInitTree4 :=
  (.split 2 ⟨true, 11, 20⟩ .leafEmpty (.split 2 ⟨true, 11, 40⟩ .leafEmpty (.split 2 ⟨true, 11, 80⟩ .leafEmpty (.split 1 ⟨false, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨true, 11, 160⟩ .leafEmpty .leafOk) (.split 2 ⟨true, 11, 160⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨true, 11, 160⟩ .leafEmpty .leafOk) (.split 2 ⟨true, 11, 160⟩ .leafOk .leafOk))) .leafEmpty))))

private theorem st_B0_3_ok1 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t1 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t2 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_B0_3_t0 st_B0_3_t1

private theorem st_B0_3_ok2 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t2 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok0 st_B0_3_ok1

@[expose] def st_B0_3_t3 : FiniteInitTree4 :=
  (.split 2 ⟨false, 11, 20⟩ (.split 2 ⟨false, 11, 40⟩ (.split 2 ⟨false, 11, 80⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty) .leafEmpty)

private theorem st_B0_3_ok3 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t3 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t4 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 3 ⟨false, 59659, 125000⟩ .leafOk (.split 2 ⟨false, 11, 160⟩ .leafOk .leafOk)) (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨false, 11, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 11, 160⟩ .leafOk .leafOk))) .leafEmpty)

private theorem st_B0_3_ok4 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t4 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t5 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk)

private theorem st_B0_3_ok5 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t5 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t6 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 33, 160⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk) .leafEmpty)))

private theorem st_B0_3_ok6 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t6 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t7 : FiniteInitTree4 :=
  (.split 2 ⟨false, 33, 160⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) .leafEmpty))

private theorem st_B0_3_ok7 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_3_t7 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t8 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ (.split 3 ⟨false, 122159, 250000⟩ .leafEmpty (.split 2 ⟨false, 11, 64⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 11, 64⟩ .leafEmpty .leafOk) (.split 2 ⟨false, 11, 64⟩ .leafEmpty .leafOk))) .leafEmpty)

private theorem st_B0_3_ok8 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 33, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t8 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t9 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 77, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 77, 320⟩ .leafOk .leafOk))) .leafEmpty)

private theorem st_B0_3_ok9 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 160⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t9 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t10 : FiniteInitTree4 := .split 2 ⟨false, 33, 160⟩ st_B0_3_t8 st_B0_3_t9

private theorem st_B0_3_ok10 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t10 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 33, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 160⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok8 st_B0_3_ok9

@[expose] def st_B0_3_t11 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ st_B0_3_t7 st_B0_3_t10

private theorem st_B0_3_ok11 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t11 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok7 st_B0_3_ok10

@[expose] def st_B0_3_t12 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ st_B0_3_t6 st_B0_3_t11

private theorem st_B0_3_ok12 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t12 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok6 st_B0_3_ok11

@[expose] def st_B0_3_t13 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ st_B0_3_t5 st_B0_3_t12

private theorem st_B0_3_ok13 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t13 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok5 st_B0_3_ok12

@[expose] def st_B0_3_t14 : FiniteInitTree4 := .split 2 ⟨false, 11, 80⟩ st_B0_3_t4 st_B0_3_t13

private theorem st_B0_3_ok14 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t14 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok4 st_B0_3_ok13

@[expose] def st_B0_3_t15 : FiniteInitTree4 :=
  .leafOk

private theorem st_B0_3_ok15 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t15 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t16 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 11, 32⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_3_ok16 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t16 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t17 : FiniteInitTree4 :=
  (.split 2 ⟨false, 11, 32⟩ (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafOk (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 116477, 250000⟩ .leafEmpty (.split 2 ⟨false, 121, 320⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty))))))

private theorem st_B0_3_ok17 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_3_t17 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t18 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 122159, 250000⟩ .leafEmpty (.split 2 ⟨false, 99, 320⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty)))))

private theorem st_B0_3_ok18 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t18 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t19 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)

private theorem st_B0_3_ok19 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t19 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t20 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_3_ok20 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t20 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t21 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_3_ok21 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t21 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t22 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_3_t20 st_B0_3_t21

private theorem st_B0_3_ok22 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t22 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok20 st_B0_3_ok21

@[expose] def st_B0_3_t23 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_3_t19 st_B0_3_t22

private theorem st_B0_3_ok23 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t23 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok19 st_B0_3_ok22

@[expose] def st_B0_3_t24 : FiniteInitTree4 := .split 2 ⟨false, 11, 32⟩ st_B0_3_t18 st_B0_3_t23

private theorem st_B0_3_ok24 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t24 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok18 st_B0_3_ok23

@[expose] def st_B0_3_t25 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ st_B0_3_t17 st_B0_3_t24

private theorem st_B0_3_ok25 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t25 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok17 st_B0_3_ok24

@[expose] def st_B0_3_t26 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ st_B0_3_t16 st_B0_3_t25

private theorem st_B0_3_ok26 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t26 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok16 st_B0_3_ok25

@[expose] def st_B0_3_t27 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ st_B0_3_t15 st_B0_3_t26

private theorem st_B0_3_ok27 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t27 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok15 st_B0_3_ok26

@[expose] def st_B0_3_t28 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_3_ok28 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t28 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t29 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 77, 160⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty)))

private theorem st_B0_3_ok29 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t29 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t30 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ .leafOk (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 116477, 250000⟩ .leafEmpty (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 47159, 100000⟩ .leafEmpty (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)))))))))

private theorem st_B0_3_ok30 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_3_t30 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t31 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_3_ok31 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_3_t31 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t32 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_3_ok32 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_3_t32 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t33 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_3_ok33 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨116477, 250000⟩ } st_B0_3_t33 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t34 : FiniteInitTree4 :=
  (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 47159, 100000⟩ .leafEmpty (.split 2 ⟨false, 319, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty .leafEmpty))))) (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 47159, 100000⟩ .leafEmpty (.split 2 ⟨false, 341, 640⟩ .leafOk .leafEmpty)))))

private theorem st_B0_3_ok34 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ } st_B0_3_t34 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t35 : FiniteInitTree4 := .split 3 ⟨false, 116477, 250000⟩ st_B0_3_t33 st_B0_3_t34

private theorem st_B0_3_ok35 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_3_t35 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨116477, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok33 st_B0_3_ok34

@[expose] def st_B0_3_t36 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_3_t32 st_B0_3_t35

private theorem st_B0_3_ok36 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_3_t36 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok32 st_B0_3_ok35

@[expose] def st_B0_3_t37 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_3_t31 st_B0_3_t36

private theorem st_B0_3_ok37 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_3_t37 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok31 st_B0_3_ok36

@[expose] def st_B0_3_t38 : FiniteInitTree4 := .split 2 ⟨false, 77, 160⟩ st_B0_3_t30 st_B0_3_t37

private theorem st_B0_3_ok38 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_3_t38 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok30 st_B0_3_ok37

@[expose] def st_B0_3_t39 : FiniteInitTree4 :=
  .leafOk

private theorem st_B0_3_ok39 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t39 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t40 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_3_ok40 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t40 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t41 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 241477, 500000⟩ .leafEmpty (.split 2 ⟨false, 55, 128⟩ .leafEmpty (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty))) (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 55, 128⟩ .leafEmpty (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 55, 128⟩ .leafEmpty (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)))))

private theorem st_B0_3_ok41 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_3_t41 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t42 : FiniteInitTree4 :=
  .leafOk

private theorem st_B0_3_ok42 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_3_t42 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t43 : FiniteInitTree4 :=
  (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)))

private theorem st_B0_3_ok43 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_3_t43 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t44 : FiniteInitTree4 :=
  (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk (.split 0 ⟨false, 35, 32⟩ .leafEmpty (.split 3 ⟨false, 97159, 200000⟩ .leafOk .leafEmpty)))))

private theorem st_B0_3_ok44 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_3_t44 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t45 : FiniteInitTree4 := .split 0 ⟨false, 87, 80⟩ st_B0_3_t43 st_B0_3_t44

private theorem st_B0_3_ok45 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_3_t45 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok43 st_B0_3_ok44

@[expose] def st_B0_3_t46 : FiniteInitTree4 := .split 1 ⟨false, 1772799, 8000000⟩ st_B0_3_t42 st_B0_3_t45

private theorem st_B0_3_ok46 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_3_t46 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok42 st_B0_3_ok45

@[expose] def st_B0_3_t47 : FiniteInitTree4 := .split 2 ⟨false, 143, 320⟩ st_B0_3_t41 st_B0_3_t46

private theorem st_B0_3_ok47 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_3_t47 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok41 st_B0_3_ok46

@[expose] def st_B0_3_t48 : FiniteInitTree4 :=
  (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty))

private theorem st_B0_3_ok48 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } st_B0_3_t48 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t49 : FiniteInitTree4 := .split 3 ⟨false, 122159, 250000⟩ st_B0_3_t47 st_B0_3_t48

private theorem st_B0_3_ok49 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t49 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok47 st_B0_3_ok48

@[expose] def st_B0_3_t50 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_3_t40 st_B0_3_t49

private theorem st_B0_3_ok50 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t50 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok40 st_B0_3_ok49

@[expose] def st_B0_3_t51 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_3_t39 st_B0_3_t50

private theorem st_B0_3_ok51 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t51 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok39 st_B0_3_ok50

@[expose] def st_B0_3_t52 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_3_ok52 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t52 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t53 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty))

private theorem st_B0_3_ok53 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t53 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t54 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_3_ok54 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_3_t54 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t55 : FiniteInitTree4 :=
  (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 319, 640⟩ .leafOk .leafOk) (.split 2 ⟨false, 319, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafOk) .leafOk))

private theorem st_B0_3_ok55 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_3_t55 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t56 : FiniteInitTree4 :=
  (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 319, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk (.split 0 ⟨false, 35, 32⟩ .leafOk .leafOk)) (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty .leafOk)) (.split 2 ⟨false, 319, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk (.split 0 ⟨false, 35, 32⟩ .leafOk (.split 3 ⟨false, 97159, 200000⟩ .leafOk .leafEmpty))) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk (.split 0 ⟨false, 35, 32⟩ .leafOk .leafOk))))

private theorem st_B0_3_ok56 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_3_t56 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t57 : FiniteInitTree4 := .split 0 ⟨false, 87, 80⟩ st_B0_3_t55 st_B0_3_t56

private theorem st_B0_3_ok57 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_3_t57 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok55 st_B0_3_ok56

@[expose] def st_B0_3_t58 : FiniteInitTree4 := .split 1 ⟨false, 1772799, 8000000⟩ st_B0_3_t54 st_B0_3_t57

private theorem st_B0_3_ok58 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_3_t58 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok54 st_B0_3_ok57

@[expose] def st_B0_3_t59 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 241477, 500000⟩ .leafEmpty (.split 2 ⟨false, 341, 640⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 341, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty .leafOk) .leafEmpty) (.split 2 ⟨false, 341, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty (.split 0 ⟨false, 35, 32⟩ .leafOk .leafOk)) .leafEmpty))))

private theorem st_B0_3_ok59 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_3_t59 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t60 : FiniteInitTree4 := .split 2 ⟨false, 33, 64⟩ st_B0_3_t58 st_B0_3_t59

private theorem st_B0_3_ok60 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_3_t60 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok58 st_B0_3_ok59

@[expose] def st_B0_3_t61 : FiniteInitTree4 :=
  (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty))

private theorem st_B0_3_ok61 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } st_B0_3_t61 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t62 : FiniteInitTree4 := .split 3 ⟨false, 122159, 250000⟩ st_B0_3_t60 st_B0_3_t61

private theorem st_B0_3_ok62 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t62 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok60 st_B0_3_ok61

@[expose] def st_B0_3_t63 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_3_t53 st_B0_3_t62

private theorem st_B0_3_ok63 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t63 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok53 st_B0_3_ok62

@[expose] def st_B0_3_t64 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_3_t52 st_B0_3_t63

private theorem st_B0_3_ok64 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t64 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok52 st_B0_3_ok63

@[expose] def st_B0_3_t65 : FiniteInitTree4 := .split 2 ⟨false, 77, 160⟩ st_B0_3_t51 st_B0_3_t64

private theorem st_B0_3_ok65 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_3_t65 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok51 st_B0_3_ok64

@[expose] def st_B0_3_t66 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ st_B0_3_t38 st_B0_3_t65

private theorem st_B0_3_ok66 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t66 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok38 st_B0_3_ok65

@[expose] def st_B0_3_t67 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ st_B0_3_t29 st_B0_3_t66

private theorem st_B0_3_ok67 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t67 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok29 st_B0_3_ok66

@[expose] def st_B0_3_t68 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ st_B0_3_t28 st_B0_3_t67

private theorem st_B0_3_ok68 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t68 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok28 st_B0_3_ok67

@[expose] def st_B0_3_t69 : FiniteInitTree4 := .split 2 ⟨false, 33, 80⟩ st_B0_3_t27 st_B0_3_t68

private theorem st_B0_3_ok69 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t69 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok27 st_B0_3_ok68

@[expose] def st_B0_3_t70 : FiniteInitTree4 := .split 2 ⟨false, 11, 40⟩ st_B0_3_t14 st_B0_3_t69

private theorem st_B0_3_ok70 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t70 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok14 st_B0_3_ok69

@[expose] def st_B0_3_t71 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_3_ok71 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 20⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t71 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_3_t72 : FiniteInitTree4 := .split 2 ⟨false, 11, 20⟩ st_B0_3_t70 st_B0_3_t71

private theorem st_B0_3_ok72 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t72 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 20⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok70 st_B0_3_ok71

@[expose] def st_B0_3_t73 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_B0_3_t3 st_B0_3_t72

private theorem st_B0_3_ok73 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t73 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok3 st_B0_3_ok72

@[expose] def st_B0_3_t74 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ st_B0_3_t2 st_B0_3_t73

private theorem st_B0_3_ok74 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1142631864645671603⟩, ⟨false, 1142631864645671604⟩⟩) (some ⟨false, 1141635210121799169⟩) hcS_B0 ⟨false, 1094898816037809754⟩ ⟨false, 1099012878076418735⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_3_t74 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_3_ok2 st_B0_3_ok73

@[expose] def st_B0_3 : FiniteInitStageSpec :=
  { rawIn := (some ⟨24776879, 25000000⟩), dIn := (some ⟨9902107, 10000000⟩), rawTarget := ⟨47483667, 50000000⟩, dTarget := ⟨23831043, 25000000⟩, tree := st_B0_3_t74 }

private theorem st_B0_3_ok :
    checkInitStage15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 hcS_B0 root_B0 (some ⟨24776879, 25000000⟩) (some ⟨9902107, 10000000⟩) st_B0_3 = some ((some ⟨47483667, 50000000⟩), (some ⟨23831043, 25000000⟩)) :=
  checkInitStage15To19_of_tree (by prawitz_kernel_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) st_B0_3_ok74 (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)

@[expose] def st_B0_4_t0 : FiniteInitTree4 :=
  (.split 2 ⟨true, 11, 20⟩ .leafEmpty (.split 2 ⟨true, 11, 40⟩ (.split 2 ⟨true, 33, 80⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk) .leafOk)) (.split 2 ⟨true, 11, 80⟩ (.split 1 ⟨true, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty .leafOk))))

private theorem st_B0_4_ok0 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t0 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t1 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_4_ok1 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨true, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t1 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t2 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_4_ok2 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t2 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t3 : FiniteInitTree4 :=
  (.split 2 ⟨true, 11, 80⟩ .leafEmpty (.split 1 ⟨false, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨true, 11, 160⟩ .leafEmpty .leafOk) (.split 2 ⟨true, 11, 160⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨true, 11, 160⟩ .leafEmpty .leafOk) (.split 2 ⟨true, 11, 160⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty)))) .leafEmpty))

private theorem st_B0_4_ok3 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t3 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t4 : FiniteInitTree4 := .split 2 ⟨true, 11, 40⟩ st_B0_4_t2 st_B0_4_t3

private theorem st_B0_4_ok4 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t4 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok2 st_B0_4_ok3

@[expose] def st_B0_4_t5 : FiniteInitTree4 := .split 2 ⟨true, 11, 20⟩ st_B0_4_t1 st_B0_4_t4

private theorem st_B0_4_ok5 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t5 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨true, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok1 st_B0_4_ok4

@[expose] def st_B0_4_t6 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_B0_4_t0 st_B0_4_t5

private theorem st_B0_4_ok6 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t6 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok0 st_B0_4_ok5

@[expose] def st_B0_4_t7 : FiniteInitTree4 :=
  (.split 2 ⟨false, 11, 20⟩ (.split 2 ⟨false, 11, 40⟩ (.split 2 ⟨false, 11, 80⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty) .leafEmpty)

private theorem st_B0_4_ok7 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t7 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t8 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 3 ⟨false, 59659, 125000⟩ .leafOk (.split 2 ⟨false, 11, 160⟩ .leafOk .leafOk)) (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨false, 11, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 11, 160⟩ .leafOk .leafOk))) .leafEmpty)

private theorem st_B0_4_ok8 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t8 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t9 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk)

private theorem st_B0_4_ok9 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t9 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t10 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 33, 160⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk) .leafEmpty)))

private theorem st_B0_4_ok10 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t10 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t11 : FiniteInitTree4 :=
  (.split 2 ⟨false, 33, 160⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 3 ⟨false, 116477, 250000⟩ (.split 2 ⟨false, 77, 320⟩ .leafEmpty .leafOk) (.split 2 ⟨false, 77, 320⟩ .leafOk .leafOk))) .leafEmpty))

private theorem st_B0_4_ok11 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_4_t11 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t12 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ (.split 3 ⟨false, 122159, 250000⟩ .leafEmpty (.split 2 ⟨false, 11, 64⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 11, 64⟩ .leafEmpty .leafOk) (.split 2 ⟨false, 11, 64⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty)

private theorem st_B0_4_ok12 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 33, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t12 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t13 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 77, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 77, 320⟩ .leafOk .leafOk)) (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 77, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 77, 320⟩ .leafOk .leafOk))) .leafEmpty)

private theorem st_B0_4_ok13 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 160⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t13 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t14 : FiniteInitTree4 := .split 2 ⟨false, 33, 160⟩ st_B0_4_t12 st_B0_4_t13

private theorem st_B0_4_ok14 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t14 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 33, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 160⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok12 st_B0_4_ok13

@[expose] def st_B0_4_t15 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ st_B0_4_t11 st_B0_4_t14

private theorem st_B0_4_ok15 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t15 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok11 st_B0_4_ok14

@[expose] def st_B0_4_t16 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ st_B0_4_t10 st_B0_4_t15

private theorem st_B0_4_ok16 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t16 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok10 st_B0_4_ok15

@[expose] def st_B0_4_t17 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ st_B0_4_t9 st_B0_4_t16

private theorem st_B0_4_ok17 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t17 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok9 st_B0_4_ok16

@[expose] def st_B0_4_t18 : FiniteInitTree4 := .split 2 ⟨false, 11, 80⟩ st_B0_4_t8 st_B0_4_t17

private theorem st_B0_4_ok18 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t18 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok8 st_B0_4_ok17

@[expose] def st_B0_4_t19 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk)

private theorem st_B0_4_ok19 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t19 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t20 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 11, 32⟩ (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_4_ok20 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t20 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t21 : FiniteInitTree4 :=
  (.split 2 ⟨false, 11, 32⟩ (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 116477, 250000⟩ .leafEmpty (.split 2 ⟨false, 121, 320⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty))))))

private theorem st_B0_4_ok21 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_4_t21 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t22 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 99, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 99, 320⟩ .leafOk .leafOk))) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 122159, 250000⟩ .leafEmpty (.split 2 ⟨false, 99, 320⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty)))))

private theorem st_B0_4_ok22 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t22 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t23 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)

private theorem st_B0_4_ok23 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t23 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t24 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_4_ok24 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t24 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t25 : FiniteInitTree4 :=
  (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk (.split 3 ⟨false, 241477, 500000⟩ .leafOk (.split 2 ⟨false, 231, 640⟩ .leafOk .leafOk))) .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty))

private theorem st_B0_4_ok25 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t25 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t26 : FiniteInitTree4 :=
  (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 247159, 500000⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 247159, 500000⟩ (.split 2 ⟨false, 231, 640⟩ .leafOk .leafOk) .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk (.split 3 ⟨false, 247159, 500000⟩ .leafOk .leafEmpty)) .leafEmpty))

private theorem st_B0_4_ok26 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } st_B0_4_t26 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t27 : FiniteInitTree4 := .split 3 ⟨false, 122159, 250000⟩ st_B0_4_t25 st_B0_4_t26

private theorem st_B0_4_ok27 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t27 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok25 st_B0_4_ok26

@[expose] def st_B0_4_t28 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_4_t24 st_B0_4_t27

private theorem st_B0_4_ok28 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t28 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok24 st_B0_4_ok27

@[expose] def st_B0_4_t29 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_4_t23 st_B0_4_t28

private theorem st_B0_4_ok29 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t29 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok23 st_B0_4_ok28

@[expose] def st_B0_4_t30 : FiniteInitTree4 := .split 2 ⟨false, 11, 32⟩ st_B0_4_t22 st_B0_4_t29

private theorem st_B0_4_ok30 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t30 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok22 st_B0_4_ok29

@[expose] def st_B0_4_t31 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ st_B0_4_t21 st_B0_4_t30

private theorem st_B0_4_ok31 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t31 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok21 st_B0_4_ok30

@[expose] def st_B0_4_t32 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ st_B0_4_t20 st_B0_4_t31

private theorem st_B0_4_ok32 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t32 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok20 st_B0_4_ok31

@[expose] def st_B0_4_t33 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ st_B0_4_t19 st_B0_4_t32

private theorem st_B0_4_ok33 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t33 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok19 st_B0_4_ok32

@[expose] def st_B0_4_t34 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_4_ok34 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t34 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t35 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 77, 160⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty)))

private theorem st_B0_4_ok35 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t35 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t36 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ .leafOk (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 116477, 250000⟩ .leafEmpty (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 47159, 100000⟩ .leafEmpty (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)))))))))

private theorem st_B0_4_ok36 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_4_t36 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t37 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_4_ok37 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_4_t37 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t38 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_4_ok38 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_4_t38 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t39 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_4_ok39 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨116477, 250000⟩ } st_B0_4_t39 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t40 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 47159, 100000⟩ .leafEmpty (.split 2 ⟨false, 319, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty .leafEmpty)))))

private theorem st_B0_4_ok40 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ } st_B0_4_t40 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t41 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 47159, 100000⟩ .leafEmpty (.split 2 ⟨false, 341, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem st_B0_4_ok41 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ } st_B0_4_t41 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t42 : FiniteInitTree4 := .split 2 ⟨false, 33, 64⟩ st_B0_4_t40 st_B0_4_t41

private theorem st_B0_4_ok42 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ } st_B0_4_t42 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok40 st_B0_4_ok41

@[expose] def st_B0_4_t43 : FiniteInitTree4 := .split 3 ⟨false, 116477, 250000⟩ st_B0_4_t39 st_B0_4_t42

private theorem st_B0_4_ok43 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_4_t43 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨116477, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok39 st_B0_4_ok42

@[expose] def st_B0_4_t44 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_4_t38 st_B0_4_t43

private theorem st_B0_4_ok44 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_4_t44 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok38 st_B0_4_ok43

@[expose] def st_B0_4_t45 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_4_t37 st_B0_4_t44

private theorem st_B0_4_ok45 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_4_t45 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok37 st_B0_4_ok44

@[expose] def st_B0_4_t46 : FiniteInitTree4 := .split 2 ⟨false, 77, 160⟩ st_B0_4_t36 st_B0_4_t45

private theorem st_B0_4_ok46 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_4_t46 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok36 st_B0_4_ok45

@[expose] def st_B0_4_t47 : FiniteInitTree4 :=
  .leafOk

private theorem st_B0_4_ok47 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t47 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t48 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_4_ok48 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t48 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t49 : FiniteInitTree4 :=
  (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)

private theorem st_B0_4_ok49 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t49 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t50 : FiniteInitTree4 :=
  (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 241477, 500000⟩ .leafEmpty (.split 2 ⟨false, 55, 128⟩ .leafEmpty (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty))) (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 55, 128⟩ .leafEmpty (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 55, 128⟩ .leafEmpty (.split 1 ⟨false, 759771, 3200000⟩ (.split 0 ⟨false, 35, 32⟩ .leafOk .leafOk) .leafEmpty))))

private theorem st_B0_4_ok50 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t50 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t51 : FiniteInitTree4 := .split 1 ⟨false, 1772799, 8000000⟩ st_B0_4_t49 st_B0_4_t50

private theorem st_B0_4_ok51 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t51 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok49 st_B0_4_ok50

@[expose] def st_B0_4_t52 : FiniteInitTree4 :=
  .leafOk

private theorem st_B0_4_ok52 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t52 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t53 : FiniteInitTree4 :=
  (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)))

private theorem st_B0_4_ok53 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t53 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t54 : FiniteInitTree4 :=
  (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk (.split 0 ⟨false, 35, 32⟩ .leafEmpty (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 121, 256⟩ .leafEmpty (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty)) .leafEmpty)))))

private theorem st_B0_4_ok54 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t54 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t55 : FiniteInitTree4 := .split 0 ⟨false, 87, 80⟩ st_B0_4_t53 st_B0_4_t54

private theorem st_B0_4_ok55 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t55 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok53 st_B0_4_ok54

@[expose] def st_B0_4_t56 : FiniteInitTree4 := .split 1 ⟨false, 1772799, 8000000⟩ st_B0_4_t52 st_B0_4_t55

private theorem st_B0_4_ok56 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t56 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok52 st_B0_4_ok55

@[expose] def st_B0_4_t57 : FiniteInitTree4 := .split 2 ⟨false, 143, 320⟩ st_B0_4_t51 st_B0_4_t56

private theorem st_B0_4_ok57 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t57 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok51 st_B0_4_ok56

@[expose] def st_B0_4_t58 : FiniteInitTree4 :=
  (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty))

private theorem st_B0_4_ok58 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } st_B0_4_t58 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t59 : FiniteInitTree4 := .split 3 ⟨false, 122159, 250000⟩ st_B0_4_t57 st_B0_4_t58

private theorem st_B0_4_ok59 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t59 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok57 st_B0_4_ok58

@[expose] def st_B0_4_t60 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_4_t48 st_B0_4_t59

private theorem st_B0_4_ok60 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t60 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok48 st_B0_4_ok59

@[expose] def st_B0_4_t61 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_4_t47 st_B0_4_t60

private theorem st_B0_4_ok61 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t61 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok47 st_B0_4_ok60

@[expose] def st_B0_4_t62 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_4_ok62 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t62 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t63 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty))

private theorem st_B0_4_ok63 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t63 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t64 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_4_ok64 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t64 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t65 : FiniteInitTree4 :=
  (.split 2 ⟨false, 319, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty .leafEmpty))

private theorem st_B0_4_ok65 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_4_t65 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t66 : FiniteInitTree4 :=
  (.split 2 ⟨false, 319, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk (.split 0 ⟨false, 173, 160⟩ .leafEmpty (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 627, 1280⟩ .leafOk .leafOk) .leafEmpty))) (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty (.split 0 ⟨false, 173, 160⟩ .leafEmpty (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 649, 1280⟩ .leafOk .leafOk) .leafEmpty))))

private theorem st_B0_4_ok66 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t66 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t67 : FiniteInitTree4 := .split 3 ⟨false, 241477, 500000⟩ st_B0_4_t65 st_B0_4_t66

private theorem st_B0_4_ok67 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t67 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok65 st_B0_4_ok66

@[expose] def st_B0_4_t68 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 3200000⟩ .leafOk (.split 0 ⟨false, 35, 32⟩ (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 627, 1280⟩ .leafEmpty (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty))) (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 627, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty)))))

private theorem st_B0_4_ok68 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_4_t68 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t69 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty (.split 0 ⟨false, 35, 32⟩ (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 649, 1280⟩ .leafOk .leafOk)) (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 649, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk (.split 0 ⟨false, 351, 320⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafOk)))))

private theorem st_B0_4_ok69 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_4_t69 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t70 : FiniteInitTree4 := .split 2 ⟨false, 319, 640⟩ st_B0_4_t68 st_B0_4_t69

private theorem st_B0_4_ok70 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_4_t70 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok68 st_B0_4_ok69

@[expose] def st_B0_4_t71 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 3200000⟩ .leafOk (.split 0 ⟨false, 35, 32⟩ (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 627, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 627, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty)) .leafEmpty)))

private theorem st_B0_4_ok71 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t71 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t72 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 3200000⟩ .leafOk (.split 0 ⟨false, 35, 32⟩ (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 649, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafOk) .leafOk) .leafEmpty) (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 649, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk (.split 0 ⟨false, 351, 320⟩ .leafOk .leafOk)) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk (.split 0 ⟨false, 351, 320⟩ .leafOk .leafOk))) .leafEmpty)))

private theorem st_B0_4_ok72 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t72 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t73 : FiniteInitTree4 := .split 2 ⟨false, 319, 640⟩ st_B0_4_t71 st_B0_4_t72

private theorem st_B0_4_ok73 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t73 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok71 st_B0_4_ok72

@[expose] def st_B0_4_t74 : FiniteInitTree4 := .split 3 ⟨false, 241477, 500000⟩ st_B0_4_t70 st_B0_4_t73

private theorem st_B0_4_ok74 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t74 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok70 st_B0_4_ok73

@[expose] def st_B0_4_t75 : FiniteInitTree4 := .split 0 ⟨false, 87, 80⟩ st_B0_4_t67 st_B0_4_t74

private theorem st_B0_4_ok75 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t75 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok67 st_B0_4_ok74

@[expose] def st_B0_4_t76 : FiniteInitTree4 := .split 1 ⟨false, 1772799, 8000000⟩ st_B0_4_t64 st_B0_4_t75

private theorem st_B0_4_ok76 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t76 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok64 st_B0_4_ok75

@[expose] def st_B0_4_t77 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_4_ok77 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t77 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t78 : FiniteInitTree4 :=
  (.split 3 ⟨false, 241477, 500000⟩ .leafEmpty (.split 2 ⟨false, 341, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty .leafEmpty) .leafEmpty))

private theorem st_B0_4_ok78 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t78 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t79 : FiniteInitTree4 :=
  (.split 2 ⟨false, 341, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty (.split 0 ⟨false, 35, 32⟩ (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 671, 1280⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 671, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty .leafOk) .leafEmpty)))) .leafEmpty)

private theorem st_B0_4_ok79 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_4_t79 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t80 : FiniteInitTree4 :=
  (.split 2 ⟨false, 341, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty (.split 0 ⟨false, 35, 32⟩ (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 671, 1280⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 671, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty (.split 0 ⟨false, 351, 320⟩ .leafOk .leafOk)) (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty .leafOk)) .leafEmpty))) .leafEmpty)

private theorem st_B0_4_ok80 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t80 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t81 : FiniteInitTree4 := .split 3 ⟨false, 241477, 500000⟩ st_B0_4_t79 st_B0_4_t80

private theorem st_B0_4_ok81 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t81 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok79 st_B0_4_ok80

@[expose] def st_B0_4_t82 : FiniteInitTree4 := .split 0 ⟨false, 87, 80⟩ st_B0_4_t78 st_B0_4_t81

private theorem st_B0_4_ok82 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t82 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok78 st_B0_4_ok81

@[expose] def st_B0_4_t83 : FiniteInitTree4 := .split 1 ⟨false, 1772799, 8000000⟩ st_B0_4_t77 st_B0_4_t82

private theorem st_B0_4_ok83 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t83 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok77 st_B0_4_ok82

@[expose] def st_B0_4_t84 : FiniteInitTree4 := .split 2 ⟨false, 33, 64⟩ st_B0_4_t76 st_B0_4_t83

private theorem st_B0_4_ok84 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_4_t84 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok76 st_B0_4_ok83

@[expose] def st_B0_4_t85 : FiniteInitTree4 :=
  (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty))

private theorem st_B0_4_ok85 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } st_B0_4_t85 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t86 : FiniteInitTree4 := .split 3 ⟨false, 122159, 250000⟩ st_B0_4_t84 st_B0_4_t85

private theorem st_B0_4_ok86 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t86 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok84 st_B0_4_ok85

@[expose] def st_B0_4_t87 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_4_t63 st_B0_4_t86

private theorem st_B0_4_ok87 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t87 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok63 st_B0_4_ok86

@[expose] def st_B0_4_t88 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_4_t62 st_B0_4_t87

private theorem st_B0_4_ok88 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t88 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok62 st_B0_4_ok87

@[expose] def st_B0_4_t89 : FiniteInitTree4 := .split 2 ⟨false, 77, 160⟩ st_B0_4_t61 st_B0_4_t88

private theorem st_B0_4_ok89 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_4_t89 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok61 st_B0_4_ok88

@[expose] def st_B0_4_t90 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ st_B0_4_t46 st_B0_4_t89

private theorem st_B0_4_ok90 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t90 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok46 st_B0_4_ok89

@[expose] def st_B0_4_t91 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ st_B0_4_t35 st_B0_4_t90

private theorem st_B0_4_ok91 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t91 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok35 st_B0_4_ok90

@[expose] def st_B0_4_t92 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ st_B0_4_t34 st_B0_4_t91

private theorem st_B0_4_ok92 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t92 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok34 st_B0_4_ok91

@[expose] def st_B0_4_t93 : FiniteInitTree4 := .split 2 ⟨false, 33, 80⟩ st_B0_4_t33 st_B0_4_t92

private theorem st_B0_4_ok93 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t93 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok33 st_B0_4_ok92

@[expose] def st_B0_4_t94 : FiniteInitTree4 := .split 2 ⟨false, 11, 40⟩ st_B0_4_t18 st_B0_4_t93

private theorem st_B0_4_ok94 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t94 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok18 st_B0_4_ok93

@[expose] def st_B0_4_t95 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_4_ok95 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 20⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t95 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_4_t96 : FiniteInitTree4 := .split 2 ⟨false, 11, 20⟩ st_B0_4_t94 st_B0_4_t95

private theorem st_B0_4_ok96 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t96 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 20⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok94 st_B0_4_ok95

@[expose] def st_B0_4_t97 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_B0_4_t7 st_B0_4_t96

private theorem st_B0_4_ok97 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t97 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok7 st_B0_4_ok96

@[expose] def st_B0_4_t98 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ st_B0_4_t6 st_B0_4_t97

private theorem st_B0_4_ok98 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1094898816037809754⟩, ⟨false, 1094898816037809755⟩⟩) (some ⟨false, 1099012878076418736⟩) hcS_B0 ⟨false, 1065931640176132632⟩ ⟨false, 1074739441656651869⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_4_t98 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_4_ok6 st_B0_4_ok97

@[expose] def st_B0_4 : FiniteInitStageSpec :=
  { rawIn := (some ⟨47483667, 50000000⟩), dIn := (some ⟨23831043, 25000000⟩), rawTarget := ⟨5778427, 6250000⟩, dTarget := ⟨93218787, 100000000⟩, tree := st_B0_4_t98 }

private theorem st_B0_4_ok :
    checkInitStage15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 hcS_B0 root_B0 (some ⟨47483667, 50000000⟩) (some ⟨23831043, 25000000⟩) st_B0_4 = some ((some ⟨5778427, 6250000⟩), (some ⟨93218787, 100000000⟩)) :=
  checkInitStage15To19_of_tree (by prawitz_kernel_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) st_B0_4_ok98 (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)

@[expose] def st_B0_5_t0 : FiniteInitTree4 :=
  (.split 2 ⟨true, 11, 20⟩ .leafEmpty (.split 2 ⟨true, 11, 40⟩ (.split 2 ⟨true, 33, 80⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk) .leafOk)) (.split 2 ⟨true, 11, 80⟩ (.split 1 ⟨true, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty .leafOk))))

private theorem st_B0_5_ok0 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t0 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t1 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_5_ok1 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨true, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t1 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t2 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_5_ok2 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t2 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t3 : FiniteInitTree4 :=
  (.split 2 ⟨true, 11, 80⟩ .leafEmpty (.split 1 ⟨false, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨true, 11, 160⟩ .leafEmpty .leafOk) (.split 2 ⟨true, 11, 160⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨true, 11, 160⟩ .leafEmpty .leafOk) (.split 2 ⟨true, 11, 160⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty)))) .leafEmpty))

private theorem st_B0_5_ok3 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t3 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t4 : FiniteInitTree4 := .split 2 ⟨true, 11, 40⟩ st_B0_5_t2 st_B0_5_t3

private theorem st_B0_5_ok4 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t4 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok2 st_B0_5_ok3

@[expose] def st_B0_5_t5 : FiniteInitTree4 := .split 2 ⟨true, 11, 20⟩ st_B0_5_t1 st_B0_5_t4

private theorem st_B0_5_ok5 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t5 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨true, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok1 st_B0_5_ok4

@[expose] def st_B0_5_t6 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_B0_5_t0 st_B0_5_t5

private theorem st_B0_5_ok6 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t6 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok0 st_B0_5_ok5

@[expose] def st_B0_5_t7 : FiniteInitTree4 :=
  (.split 2 ⟨false, 11, 20⟩ (.split 2 ⟨false, 11, 40⟩ (.split 2 ⟨false, 11, 80⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty) .leafEmpty)

private theorem st_B0_5_ok7 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t7 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t8 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨false, 11, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 11, 160⟩ .leafOk .leafOk)) (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨false, 11, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 11, 160⟩ .leafOk .leafOk))) .leafEmpty)

private theorem st_B0_5_ok8 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t8 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t9 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ .leafOk (.split 3 ⟨false, 59659, 125000⟩ .leafOk (.split 2 ⟨false, 33, 160⟩ .leafOk .leafOk)))

private theorem st_B0_5_ok9 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t9 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t10 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 33, 160⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 41, 40⟩ .leafOk (.split 3 ⟨false, 122159, 250000⟩ .leafOk (.split 2 ⟨false, 77, 320⟩ .leafOk .leafOk))) .leafEmpty)))

private theorem st_B0_5_ok10 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t10 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t11 : FiniteInitTree4 :=
  (.split 2 ⟨false, 33, 160⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ (.split 3 ⟨false, 116477, 250000⟩ .leafEmpty (.split 2 ⟨false, 77, 320⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 116477, 250000⟩ (.split 2 ⟨false, 77, 320⟩ .leafEmpty .leafOk) (.split 2 ⟨false, 77, 320⟩ .leafOk .leafOk))) .leafEmpty))

private theorem st_B0_5_ok11 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_5_t11 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t12 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ (.split 3 ⟨false, 122159, 250000⟩ .leafEmpty (.split 2 ⟨false, 11, 64⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 11, 64⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 11, 64⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty)

private theorem st_B0_5_ok12 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 33, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t12 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t13 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 77, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 77, 320⟩ .leafOk .leafOk)) (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 77, 320⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty) .leafOk) (.split 2 ⟨false, 77, 320⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty) .leafOk))) .leafEmpty)

private theorem st_B0_5_ok13 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 160⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t13 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t14 : FiniteInitTree4 := .split 2 ⟨false, 33, 160⟩ st_B0_5_t12 st_B0_5_t13

private theorem st_B0_5_ok14 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t14 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 33, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 160⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok12 st_B0_5_ok13

@[expose] def st_B0_5_t15 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ st_B0_5_t11 st_B0_5_t14

private theorem st_B0_5_ok15 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t15 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok11 st_B0_5_ok14

@[expose] def st_B0_5_t16 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ st_B0_5_t10 st_B0_5_t15

private theorem st_B0_5_ok16 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t16 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok10 st_B0_5_ok15

@[expose] def st_B0_5_t17 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ st_B0_5_t9 st_B0_5_t16

private theorem st_B0_5_ok17 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t17 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok9 st_B0_5_ok16

@[expose] def st_B0_5_t18 : FiniteInitTree4 := .split 2 ⟨false, 11, 80⟩ st_B0_5_t8 st_B0_5_t17

private theorem st_B0_5_ok18 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t18 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok8 st_B0_5_ok17

@[expose] def st_B0_5_t19 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk)

private theorem st_B0_5_ok19 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t19 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t20 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 11, 32⟩ (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_5_ok20 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t20 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t21 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 3 ⟨false, 116477, 250000⟩ .leafOk (.split 2 ⟨false, 99, 320⟩ .leafOk .leafOk))) .leafEmpty)

private theorem st_B0_5_ok21 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_5_t21 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t22 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 116477, 250000⟩ .leafEmpty (.split 2 ⟨false, 121, 320⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty)))))

private theorem st_B0_5_ok22 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_5_t22 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t23 : FiniteInitTree4 := .split 2 ⟨false, 11, 32⟩ st_B0_5_t21 st_B0_5_t22

private theorem st_B0_5_ok23 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_5_t23 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok21 st_B0_5_ok22

@[expose] def st_B0_5_t24 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ (.split 3 ⟨false, 122159, 250000⟩ .leafOk .leafOk) (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 99, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 99, 320⟩ .leafOk .leafOk))) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 122159, 250000⟩ .leafEmpty (.split 2 ⟨false, 99, 320⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty)))))

private theorem st_B0_5_ok24 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t24 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t25 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)

private theorem st_B0_5_ok25 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t25 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t26 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 247159, 500000⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty)))

private theorem st_B0_5_ok26 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t26 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t27 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 241477, 500000⟩ .leafEmpty (.split 2 ⟨false, 231, 640⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 231, 640⟩ .leafEmpty .leafOk) (.split 2 ⟨false, 231, 640⟩ .leafOk .leafOk))) .leafEmpty)

private theorem st_B0_5_ok27 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 121, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t27 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t28 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 253, 640⟩ .leafOk .leafOk) (.split 2 ⟨false, 253, 640⟩ .leafOk .leafOk))) .leafEmpty)

private theorem st_B0_5_ok28 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 121, 320⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t28 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t29 : FiniteInitTree4 := .split 2 ⟨false, 121, 320⟩ st_B0_5_t27 st_B0_5_t28

private theorem st_B0_5_ok29 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t29 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 121, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 121, 320⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok27 st_B0_5_ok28

@[expose] def st_B0_5_t30 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 247159, 500000⟩ (.split 2 ⟨false, 231, 640⟩ .leafOk .leafOk) .leafEmpty) (.split 3 ⟨false, 247159, 500000⟩ (.split 2 ⟨false, 231, 640⟩ (.split 1 ⟨false, 3292341, 16000000⟩ .leafEmpty .leafEmpty) .leafOk) .leafEmpty)) .leafEmpty)

private theorem st_B0_5_ok30 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 121, 320⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } st_B0_5_t30 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t31 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 247159, 500000⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 247159, 500000⟩ (.split 2 ⟨false, 253, 640⟩ .leafOk .leafOk) .leafEmpty)) .leafEmpty)

private theorem st_B0_5_ok31 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 121, 320⟩, gu := ⟨false, 33, 80⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } st_B0_5_t31 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t32 : FiniteInitTree4 := .split 2 ⟨false, 121, 320⟩ st_B0_5_t30 st_B0_5_t31

private theorem st_B0_5_ok32 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } st_B0_5_t32 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 121, 320⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 121, 320⟩, gu := ⟨false, 33, 80⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok30 st_B0_5_ok31

@[expose] def st_B0_5_t33 : FiniteInitTree4 := .split 3 ⟨false, 122159, 250000⟩ st_B0_5_t29 st_B0_5_t32

private theorem st_B0_5_ok33 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t33 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok29 st_B0_5_ok32

@[expose] def st_B0_5_t34 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_5_t26 st_B0_5_t33

private theorem st_B0_5_ok34 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t34 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok26 st_B0_5_ok33

@[expose] def st_B0_5_t35 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_5_t25 st_B0_5_t34

private theorem st_B0_5_ok35 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t35 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok25 st_B0_5_ok34

@[expose] def st_B0_5_t36 : FiniteInitTree4 := .split 2 ⟨false, 11, 32⟩ st_B0_5_t24 st_B0_5_t35

private theorem st_B0_5_ok36 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t36 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok24 st_B0_5_ok35

@[expose] def st_B0_5_t37 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ st_B0_5_t23 st_B0_5_t36

private theorem st_B0_5_ok37 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t37 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok23 st_B0_5_ok36

@[expose] def st_B0_5_t38 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ st_B0_5_t20 st_B0_5_t37

private theorem st_B0_5_ok38 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t38 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok20 st_B0_5_ok37

@[expose] def st_B0_5_t39 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ st_B0_5_t19 st_B0_5_t38

private theorem st_B0_5_ok39 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t39 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok19 st_B0_5_ok38

@[expose] def st_B0_5_t40 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_5_ok40 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t40 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t41 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 77, 160⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty)))

private theorem st_B0_5_ok41 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t41 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t42 : FiniteInitTree4 :=
  .leafOk

private theorem st_B0_5_ok42 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_5_t42 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t43 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 116477, 250000⟩ .leafEmpty (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 47159, 100000⟩ .leafEmpty (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty))))))))

private theorem st_B0_5_ok43 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_5_t43 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t44 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_5_t42 st_B0_5_t43

private theorem st_B0_5_ok44 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_5_t44 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok42 st_B0_5_ok43

@[expose] def st_B0_5_t45 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_5_ok45 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_5_t45 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t46 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_5_ok46 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_5_t46 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t47 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_5_ok47 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨116477, 250000⟩ } st_B0_5_t47 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t48 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 47159, 100000⟩ .leafEmpty (.split 2 ⟨false, 319, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty .leafEmpty)))))

private theorem st_B0_5_ok48 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ } st_B0_5_t48 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t49 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 47159, 100000⟩ .leafEmpty (.split 2 ⟨false, 341, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem st_B0_5_ok49 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ } st_B0_5_t49 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t50 : FiniteInitTree4 := .split 2 ⟨false, 33, 64⟩ st_B0_5_t48 st_B0_5_t49

private theorem st_B0_5_ok50 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ } st_B0_5_t50 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok48 st_B0_5_ok49

@[expose] def st_B0_5_t51 : FiniteInitTree4 := .split 3 ⟨false, 116477, 250000⟩ st_B0_5_t47 st_B0_5_t50

private theorem st_B0_5_ok51 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_5_t51 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨116477, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok47 st_B0_5_ok50

@[expose] def st_B0_5_t52 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_5_t46 st_B0_5_t51

private theorem st_B0_5_ok52 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_5_t52 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok46 st_B0_5_ok51

@[expose] def st_B0_5_t53 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_5_t45 st_B0_5_t52

private theorem st_B0_5_ok53 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_5_t53 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok45 st_B0_5_ok52

@[expose] def st_B0_5_t54 : FiniteInitTree4 := .split 2 ⟨false, 77, 160⟩ st_B0_5_t44 st_B0_5_t53

private theorem st_B0_5_ok54 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_5_t54 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok44 st_B0_5_ok53

@[expose] def st_B0_5_t55 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)

private theorem st_B0_5_ok55 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t55 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t56 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_5_ok56 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t56 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t57 : FiniteInitTree4 :=
  (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)

private theorem st_B0_5_ok57 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t57 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t58 : FiniteInitTree4 :=
  (.split 3 ⟨false, 241477, 500000⟩ .leafEmpty (.split 2 ⟨false, 55, 128⟩ .leafEmpty (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)))

private theorem st_B0_5_ok58 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t58 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t59 : FiniteInitTree4 :=
  (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 55, 128⟩ .leafEmpty (.split 1 ⟨false, 759771, 3200000⟩ (.split 0 ⟨false, 35, 32⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 2 ⟨false, 55, 128⟩ .leafEmpty (.split 1 ⟨false, 759771, 3200000⟩ (.split 0 ⟨false, 35, 32⟩ .leafOk (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 561, 1280⟩ .leafOk .leafOk) (.split 2 ⟨false, 561, 1280⟩ .leafOk .leafOk))) .leafEmpty)))

private theorem st_B0_5_ok59 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t59 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t60 : FiniteInitTree4 := .split 0 ⟨false, 87, 80⟩ st_B0_5_t58 st_B0_5_t59

private theorem st_B0_5_ok60 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t60 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok58 st_B0_5_ok59

@[expose] def st_B0_5_t61 : FiniteInitTree4 := .split 1 ⟨false, 1772799, 8000000⟩ st_B0_5_t57 st_B0_5_t60

private theorem st_B0_5_ok61 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t61 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok57 st_B0_5_ok60

@[expose] def st_B0_5_t62 : FiniteInitTree4 :=
  (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)

private theorem st_B0_5_ok62 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t62 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t63 : FiniteInitTree4 :=
  (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)))

private theorem st_B0_5_ok63 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t63 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t64 : FiniteInitTree4 :=
  (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ (.split 0 ⟨false, 35, 32⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty))

private theorem st_B0_5_ok64 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_5_t64 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t65 : FiniteInitTree4 :=
  (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ (.split 0 ⟨false, 35, 32⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ (.split 0 ⟨false, 35, 32⟩ .leafOk .leafOk) (.split 0 ⟨false, 35, 32⟩ .leafEmpty (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 121, 256⟩ .leafEmpty (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty)) .leafEmpty))))

private theorem st_B0_5_ok65 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t65 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t66 : FiniteInitTree4 := .split 3 ⟨false, 241477, 500000⟩ st_B0_5_t64 st_B0_5_t65

private theorem st_B0_5_ok66 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t66 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok64 st_B0_5_ok65

@[expose] def st_B0_5_t67 : FiniteInitTree4 := .split 0 ⟨false, 87, 80⟩ st_B0_5_t63 st_B0_5_t66

private theorem st_B0_5_ok67 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t67 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok63 st_B0_5_ok66

@[expose] def st_B0_5_t68 : FiniteInitTree4 := .split 1 ⟨false, 1772799, 8000000⟩ st_B0_5_t62 st_B0_5_t67

private theorem st_B0_5_ok68 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t68 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok62 st_B0_5_ok67

@[expose] def st_B0_5_t69 : FiniteInitTree4 := .split 2 ⟨false, 143, 320⟩ st_B0_5_t61 st_B0_5_t68

private theorem st_B0_5_ok69 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t69 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok61 st_B0_5_ok68

@[expose] def st_B0_5_t70 : FiniteInitTree4 :=
  (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk (.split 3 ⟨false, 247159, 500000⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty))

private theorem st_B0_5_ok70 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } st_B0_5_t70 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t71 : FiniteInitTree4 := .split 3 ⟨false, 122159, 250000⟩ st_B0_5_t69 st_B0_5_t70

private theorem st_B0_5_ok71 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t71 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok69 st_B0_5_ok70

@[expose] def st_B0_5_t72 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_5_t56 st_B0_5_t71

private theorem st_B0_5_ok72 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t72 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok56 st_B0_5_ok71

@[expose] def st_B0_5_t73 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_5_t55 st_B0_5_t72

private theorem st_B0_5_ok73 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t73 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok55 st_B0_5_ok72

@[expose] def st_B0_5_t74 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_5_ok74 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t74 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t75 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty))

private theorem st_B0_5_ok75 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t75 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t76 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_5_ok76 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t76 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t77 : FiniteInitTree4 :=
  (.split 2 ⟨false, 319, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty .leafEmpty))

private theorem st_B0_5_ok77 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_5_t77 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t78 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 3200000⟩ .leafOk (.split 0 ⟨false, 173, 160⟩ .leafEmpty (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 627, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty)) .leafEmpty)))

private theorem st_B0_5_ok78 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t78 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t79 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty (.split 0 ⟨false, 173, 160⟩ .leafEmpty (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 649, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty .leafEmpty)) .leafEmpty)))

private theorem st_B0_5_ok79 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t79 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t80 : FiniteInitTree4 := .split 2 ⟨false, 319, 640⟩ st_B0_5_t78 st_B0_5_t79

private theorem st_B0_5_ok80 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t80 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok78 st_B0_5_ok79

@[expose] def st_B0_5_t81 : FiniteInitTree4 := .split 3 ⟨false, 241477, 500000⟩ st_B0_5_t77 st_B0_5_t80

private theorem st_B0_5_ok81 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t81 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok77 st_B0_5_ok80

@[expose] def st_B0_5_t82 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 3200000⟩ .leafOk (.split 0 ⟨false, 35, 32⟩ (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 627, 1280⟩ .leafEmpty (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty))) (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 627, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty)))))

private theorem st_B0_5_ok82 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_5_t82 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t83 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_5_ok83 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_5_t83 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t84 : FiniteInitTree4 :=
  (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 649, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty .leafEmpty)))

private theorem st_B0_5_ok84 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨35, 32⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_5_t84 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t85 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_5_ok85 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨480113, 1000000⟩ } st_B0_5_t85 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t86 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk (.split 0 ⟨false, 351, 320⟩ .leafEmpty (.split 3 ⟨false, 963067, 2000000⟩ .leafEmpty (.split 2 ⟨false, 1287, 2560⟩ .leafEmpty (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)))))

private theorem st_B0_5_ok86 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨480113, 1000000⟩, mu := ⟨241477, 500000⟩ } st_B0_5_t86 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t87 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk (.split 0 ⟨false, 351, 320⟩ .leafEmpty (.split 3 ⟨false, 963067, 2000000⟩ .leafEmpty (.split 2 ⟨false, 1309, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)))))

private theorem st_B0_5_ok87 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨480113, 1000000⟩, mu := ⟨241477, 500000⟩ } st_B0_5_t87 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t88 : FiniteInitTree4 := .split 2 ⟨false, 649, 1280⟩ st_B0_5_t86 st_B0_5_t87

private theorem st_B0_5_ok88 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨480113, 1000000⟩, mu := ⟨241477, 500000⟩ } st_B0_5_t88 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨480113, 1000000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨480113, 1000000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok86 st_B0_5_ok87

@[expose] def st_B0_5_t89 : FiniteInitTree4 := .split 3 ⟨false, 480113, 1000000⟩ st_B0_5_t85 st_B0_5_t88

private theorem st_B0_5_ok89 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_5_t89 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨480113, 1000000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨480113, 1000000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok85 st_B0_5_ok88

@[expose] def st_B0_5_t90 : FiniteInitTree4 := .split 0 ⟨false, 35, 32⟩ st_B0_5_t84 st_B0_5_t89

private theorem st_B0_5_ok90 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_5_t90 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨35, 32⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok84 st_B0_5_ok89

@[expose] def st_B0_5_t91 : FiniteInitTree4 := .split 1 ⟨false, 759771, 3200000⟩ st_B0_5_t83 st_B0_5_t90

private theorem st_B0_5_ok91 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_5_t91 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok83 st_B0_5_ok90

@[expose] def st_B0_5_t92 : FiniteInitTree4 := .split 2 ⟨false, 319, 640⟩ st_B0_5_t82 st_B0_5_t91

private theorem st_B0_5_ok92 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_5_t92 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok82 st_B0_5_ok91

@[expose] def st_B0_5_t93 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 3200000⟩ .leafOk (.split 0 ⟨false, 35, 32⟩ (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 627, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 627, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty)) .leafEmpty)))

private theorem st_B0_5_ok93 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t93 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t94 : FiniteInitTree4 :=
  .leafOk

private theorem st_B0_5_ok94 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t94 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t95 : FiniteInitTree4 :=
  (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 649, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk (.split 0 ⟨false, 349, 320⟩ .leafEmpty (.split 3 ⟨false, 968749, 2000000⟩ .leafEmpty (.split 2 ⟨false, 1287, 2560⟩ .leafEmpty .leafOk)))) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk (.split 0 ⟨false, 349, 320⟩ .leafEmpty (.split 3 ⟨false, 968749, 2000000⟩ .leafEmpty (.split 2 ⟨false, 1309, 2560⟩ .leafOk .leafOk))))) .leafEmpty)

private theorem st_B0_5_ok95 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨35, 32⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t95 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t96 : FiniteInitTree4 :=
  .leafOk

private theorem st_B0_5_ok96 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 7850967, 32000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_5_t96 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t97 : FiniteInitTree4 :=
  (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1287, 2560⟩ .leafEmpty (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 1287, 2560⟩ .leafEmpty (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_5_ok97 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨351, 320⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_5_t97 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t98 : FiniteInitTree4 :=
  (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1287, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 1287, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_5_ok98 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨351, 320⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_5_t98 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t99 : FiniteInitTree4 := .split 0 ⟨false, 351, 320⟩ st_B0_5_t97 st_B0_5_t98

private theorem st_B0_5_ok99 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_5_t99 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨351, 320⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨351, 320⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok97 st_B0_5_ok98

@[expose] def st_B0_5_t100 : FiniteInitTree4 := .split 1 ⟨false, 7850967, 32000000⟩ st_B0_5_t96 st_B0_5_t99

private theorem st_B0_5_ok100 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_5_t100 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 7850967, 32000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok96 st_B0_5_ok99

@[expose] def st_B0_5_t101 : FiniteInitTree4 :=
  .leafOk

private theorem st_B0_5_ok101 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 7850967, 32000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_5_t101 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t102 : FiniteInitTree4 :=
  (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1309, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1309, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) .leafOk))

private theorem st_B0_5_ok102 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨351, 320⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_5_t102 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t103 : FiniteInitTree4 :=
  (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1309, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafOk)) (.split 2 ⟨false, 1309, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_5_ok103 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨351, 320⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_5_t103 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t104 : FiniteInitTree4 := .split 0 ⟨false, 351, 320⟩ st_B0_5_t102 st_B0_5_t103

private theorem st_B0_5_ok104 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_5_t104 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨351, 320⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨351, 320⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok102 st_B0_5_ok103

@[expose] def st_B0_5_t105 : FiniteInitTree4 := .split 1 ⟨false, 7850967, 32000000⟩ st_B0_5_t101 st_B0_5_t104

private theorem st_B0_5_ok105 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_5_t105 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 7850967, 32000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok101 st_B0_5_ok104

@[expose] def st_B0_5_t106 : FiniteInitTree4 := .split 2 ⟨false, 649, 1280⟩ st_B0_5_t100 st_B0_5_t105

private theorem st_B0_5_ok106 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_5_t106 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok100 st_B0_5_ok105

@[expose] def st_B0_5_t107 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_5_ok107 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨97159, 200000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t107 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t108 : FiniteInitTree4 := .split 3 ⟨false, 97159, 200000⟩ st_B0_5_t106 st_B0_5_t107

private theorem st_B0_5_ok108 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t108 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨97159, 200000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok106 st_B0_5_ok107

@[expose] def st_B0_5_t109 : FiniteInitTree4 := .split 0 ⟨false, 35, 32⟩ st_B0_5_t95 st_B0_5_t108

private theorem st_B0_5_ok109 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t109 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨35, 32⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok95 st_B0_5_ok108

@[expose] def st_B0_5_t110 : FiniteInitTree4 := .split 1 ⟨false, 759771, 3200000⟩ st_B0_5_t94 st_B0_5_t109

private theorem st_B0_5_ok110 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t110 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok94 st_B0_5_ok109

@[expose] def st_B0_5_t111 : FiniteInitTree4 := .split 2 ⟨false, 319, 640⟩ st_B0_5_t93 st_B0_5_t110

private theorem st_B0_5_ok111 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t111 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok93 st_B0_5_ok110

@[expose] def st_B0_5_t112 : FiniteInitTree4 := .split 3 ⟨false, 241477, 500000⟩ st_B0_5_t92 st_B0_5_t111

private theorem st_B0_5_ok112 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t112 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok92 st_B0_5_ok111

@[expose] def st_B0_5_t113 : FiniteInitTree4 := .split 0 ⟨false, 87, 80⟩ st_B0_5_t81 st_B0_5_t112

private theorem st_B0_5_ok113 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t113 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok81 st_B0_5_ok112

@[expose] def st_B0_5_t114 : FiniteInitTree4 := .split 1 ⟨false, 1772799, 8000000⟩ st_B0_5_t76 st_B0_5_t113

private theorem st_B0_5_ok114 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t114 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok76 st_B0_5_ok113

@[expose] def st_B0_5_t115 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_5_ok115 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t115 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t116 : FiniteInitTree4 :=
  (.split 3 ⟨false, 241477, 500000⟩ .leafEmpty (.split 2 ⟨false, 341, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty .leafEmpty) .leafEmpty))

private theorem st_B0_5_ok116 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t116 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t117 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_5_ok117 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_5_t117 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t118 : FiniteInitTree4 :=
  (.split 0 ⟨false, 35, 32⟩ (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 671, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 671, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty (.split 0 ⟨false, 351, 320⟩ .leafEmpty (.split 3 ⟨false, 963067, 2000000⟩ .leafEmpty (.split 2 ⟨false, 1331, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafOk) .leafOk)))) .leafEmpty)))

private theorem st_B0_5_ok118 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_5_t118 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t119 : FiniteInitTree4 := .split 1 ⟨false, 759771, 3200000⟩ st_B0_5_t117 st_B0_5_t118

private theorem st_B0_5_ok119 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_5_t119 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok117 st_B0_5_ok118

@[expose] def st_B0_5_t120 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_5_ok120 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 341, 640⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_5_t120 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t121 : FiniteInitTree4 := .split 2 ⟨false, 341, 640⟩ st_B0_5_t119 st_B0_5_t120

private theorem st_B0_5_ok121 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_5_t121 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 341, 640⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok119 st_B0_5_ok120

@[expose] def st_B0_5_t122 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_5_ok122 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t122 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t123 : FiniteInitTree4 :=
  (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 671, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty (.split 0 ⟨false, 349, 320⟩ .leafEmpty .leafOk)) .leafEmpty) .leafEmpty)

private theorem st_B0_5_ok123 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨35, 32⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t123 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t124 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_5_ok124 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 7850967, 32000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 671, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_5_t124 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t125 : FiniteInitTree4 :=
  (.split 0 ⟨false, 351, 320⟩ (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1331, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1331, 2560⟩ .leafOk .leafOk)) (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1331, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15955191, 64000000⟩ .leafEmpty .leafOk)) (.split 2 ⟨false, 1331, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15955191, 64000000⟩ .leafEmpty .leafEmpty))))

private theorem st_B0_5_ok125 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 671, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_5_t125 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t126 : FiniteInitTree4 := .split 1 ⟨false, 7850967, 32000000⟩ st_B0_5_t124 st_B0_5_t125

private theorem st_B0_5_ok126 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 671, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_5_t126 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 7850967, 32000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 671, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 671, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok124 st_B0_5_ok125

@[expose] def st_B0_5_t127 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty (.split 0 ⟨false, 351, 320⟩ .leafEmpty (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1353, 2560⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 1353, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem st_B0_5_ok127 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 671, 1280⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_5_t127 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t128 : FiniteInitTree4 := .split 2 ⟨false, 671, 1280⟩ st_B0_5_t126 st_B0_5_t127

private theorem st_B0_5_ok128 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_5_t128 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 671, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 671, 1280⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok126 st_B0_5_ok127

@[expose] def st_B0_5_t129 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_5_ok129 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨97159, 200000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t129 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t130 : FiniteInitTree4 := .split 3 ⟨false, 97159, 200000⟩ st_B0_5_t128 st_B0_5_t129

private theorem st_B0_5_ok130 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t130 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨97159, 200000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok128 st_B0_5_ok129

@[expose] def st_B0_5_t131 : FiniteInitTree4 := .split 0 ⟨false, 35, 32⟩ st_B0_5_t123 st_B0_5_t130

private theorem st_B0_5_ok131 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t131 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨35, 32⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok123 st_B0_5_ok130

@[expose] def st_B0_5_t132 : FiniteInitTree4 := .split 1 ⟨false, 759771, 3200000⟩ st_B0_5_t122 st_B0_5_t131

private theorem st_B0_5_ok132 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t132 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok122 st_B0_5_ok131

@[expose] def st_B0_5_t133 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_5_ok133 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 341, 640⟩, gu := ⟨false, 11, 20⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t133 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t134 : FiniteInitTree4 := .split 2 ⟨false, 341, 640⟩ st_B0_5_t132 st_B0_5_t133

private theorem st_B0_5_ok134 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t134 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 341, 640⟩, gu := ⟨false, 11, 20⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok132 st_B0_5_ok133

@[expose] def st_B0_5_t135 : FiniteInitTree4 := .split 3 ⟨false, 241477, 500000⟩ st_B0_5_t121 st_B0_5_t134

private theorem st_B0_5_ok135 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t135 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok121 st_B0_5_ok134

@[expose] def st_B0_5_t136 : FiniteInitTree4 := .split 0 ⟨false, 87, 80⟩ st_B0_5_t116 st_B0_5_t135

private theorem st_B0_5_ok136 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t136 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok116 st_B0_5_ok135

@[expose] def st_B0_5_t137 : FiniteInitTree4 := .split 1 ⟨false, 1772799, 8000000⟩ st_B0_5_t115 st_B0_5_t136

private theorem st_B0_5_ok137 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t137 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok115 st_B0_5_ok136

@[expose] def st_B0_5_t138 : FiniteInitTree4 := .split 2 ⟨false, 33, 64⟩ st_B0_5_t114 st_B0_5_t137

private theorem st_B0_5_ok138 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_5_t138 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok114 st_B0_5_ok137

@[expose] def st_B0_5_t139 : FiniteInitTree4 :=
  (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty))

private theorem st_B0_5_ok139 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } st_B0_5_t139 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t140 : FiniteInitTree4 := .split 3 ⟨false, 122159, 250000⟩ st_B0_5_t138 st_B0_5_t139

private theorem st_B0_5_ok140 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t140 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok138 st_B0_5_ok139

@[expose] def st_B0_5_t141 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_5_t75 st_B0_5_t140

private theorem st_B0_5_ok141 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t141 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok75 st_B0_5_ok140

@[expose] def st_B0_5_t142 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_5_t74 st_B0_5_t141

private theorem st_B0_5_ok142 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t142 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok74 st_B0_5_ok141

@[expose] def st_B0_5_t143 : FiniteInitTree4 := .split 2 ⟨false, 77, 160⟩ st_B0_5_t73 st_B0_5_t142

private theorem st_B0_5_ok143 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_5_t143 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok73 st_B0_5_ok142

@[expose] def st_B0_5_t144 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ st_B0_5_t54 st_B0_5_t143

private theorem st_B0_5_ok144 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t144 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok54 st_B0_5_ok143

@[expose] def st_B0_5_t145 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ st_B0_5_t41 st_B0_5_t144

private theorem st_B0_5_ok145 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t145 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok41 st_B0_5_ok144

@[expose] def st_B0_5_t146 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ st_B0_5_t40 st_B0_5_t145

private theorem st_B0_5_ok146 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t146 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok40 st_B0_5_ok145

@[expose] def st_B0_5_t147 : FiniteInitTree4 := .split 2 ⟨false, 33, 80⟩ st_B0_5_t39 st_B0_5_t146

private theorem st_B0_5_ok147 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t147 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok39 st_B0_5_ok146

@[expose] def st_B0_5_t148 : FiniteInitTree4 := .split 2 ⟨false, 11, 40⟩ st_B0_5_t18 st_B0_5_t147

private theorem st_B0_5_ok148 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t148 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok18 st_B0_5_ok147

@[expose] def st_B0_5_t149 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_5_ok149 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 20⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t149 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_5_t150 : FiniteInitTree4 := .split 2 ⟨false, 11, 20⟩ st_B0_5_t148 st_B0_5_t149

private theorem st_B0_5_ok150 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t150 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 20⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok148 st_B0_5_ok149

@[expose] def st_B0_5_t151 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_B0_5_t7 st_B0_5_t150

private theorem st_B0_5_ok151 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t151 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok7 st_B0_5_ok150

@[expose] def st_B0_5_t152 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ st_B0_5_t6 st_B0_5_t151

private theorem st_B0_5_ok152 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1065931640176132632⟩, ⟨false, 1065931640176132633⟩⟩) (some ⟨false, 1074739441656651870⟩) hcS_B0 ⟨false, 1052499067018108718⟩ ⟨false, 1063193889712863121⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_5_t152 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_5_ok6 st_B0_5_ok151

@[expose] def st_B0_5 : FiniteInitStageSpec :=
  { rawIn := (some ⟨5778427, 6250000⟩), dIn := (some ⟨93218787, 100000000⟩), rawTarget := ⟨45644871, 50000000⟩, dTarget := ⟨9221737, 10000000⟩, tree := st_B0_5_t152 }

private theorem st_B0_5_ok :
    checkInitStage15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 hcS_B0 root_B0 (some ⟨5778427, 6250000⟩) (some ⟨93218787, 100000000⟩) st_B0_5 = some ((some ⟨45644871, 50000000⟩), (some ⟨9221737, 10000000⟩)) :=
  checkInitStage15To19_of_tree (by prawitz_kernel_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) st_B0_5_ok152 (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)

@[expose] def st_B0_6_t0 : FiniteInitTree4 :=
  (.split 2 ⟨true, 11, 20⟩ .leafEmpty (.split 2 ⟨true, 11, 40⟩ (.split 2 ⟨true, 33, 80⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk) .leafOk)) (.split 2 ⟨true, 11, 80⟩ (.split 1 ⟨true, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty .leafOk))))

private theorem st_B0_6_ok0 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t0 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t1 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_6_ok1 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨true, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t1 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t2 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_6_ok2 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t2 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t3 : FiniteInitTree4 :=
  (.split 2 ⟨true, 11, 80⟩ .leafEmpty (.split 1 ⟨false, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨true, 11, 160⟩ .leafEmpty .leafOk) (.split 2 ⟨true, 11, 160⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨true, 11, 160⟩ .leafEmpty .leafOk) (.split 2 ⟨true, 11, 160⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty)))) .leafEmpty))

private theorem st_B0_6_ok3 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t3 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t4 : FiniteInitTree4 := .split 2 ⟨true, 11, 40⟩ st_B0_6_t2 st_B0_6_t3

private theorem st_B0_6_ok4 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t4 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok2 st_B0_6_ok3

@[expose] def st_B0_6_t5 : FiniteInitTree4 := .split 2 ⟨true, 11, 20⟩ st_B0_6_t1 st_B0_6_t4

private theorem st_B0_6_ok5 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t5 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨true, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok1 st_B0_6_ok4

@[expose] def st_B0_6_t6 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_B0_6_t0 st_B0_6_t5

private theorem st_B0_6_ok6 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t6 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok0 st_B0_6_ok5

@[expose] def st_B0_6_t7 : FiniteInitTree4 :=
  (.split 2 ⟨false, 11, 20⟩ (.split 2 ⟨false, 11, 40⟩ (.split 2 ⟨false, 11, 80⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty) .leafEmpty)

private theorem st_B0_6_ok7 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t7 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t8 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 2000000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨false, 11, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 11, 160⟩ .leafOk .leafOk)) (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨false, 11, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 11, 160⟩ .leafOk .leafOk))) .leafEmpty)

private theorem st_B0_6_ok8 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t8 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t9 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ .leafOk (.split 3 ⟨false, 59659, 125000⟩ .leafOk (.split 2 ⟨false, 33, 160⟩ .leafOk .leafOk)))

private theorem st_B0_6_ok9 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t9 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t10 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 33, 160⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 41, 40⟩ .leafOk (.split 3 ⟨false, 122159, 250000⟩ .leafOk (.split 2 ⟨false, 77, 320⟩ .leafOk .leafOk))) .leafEmpty)))

private theorem st_B0_6_ok10 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t10 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t11 : FiniteInitTree4 :=
  (.split 2 ⟨false, 33, 160⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ (.split 3 ⟨false, 116477, 250000⟩ .leafEmpty (.split 2 ⟨false, 77, 320⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 116477, 250000⟩ (.split 2 ⟨false, 77, 320⟩ .leafEmpty .leafOk) (.split 2 ⟨false, 77, 320⟩ .leafOk .leafOk))) .leafEmpty))

private theorem st_B0_6_ok11 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_6_t11 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t12 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ (.split 3 ⟨false, 122159, 250000⟩ .leafEmpty (.split 2 ⟨false, 11, 64⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 11, 64⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 11, 64⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty)

private theorem st_B0_6_ok12 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 33, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t12 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t13 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 77, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 77, 320⟩ .leafOk .leafOk)) (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 77, 320⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty) .leafOk) (.split 2 ⟨false, 77, 320⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty) .leafOk))) .leafEmpty)

private theorem st_B0_6_ok13 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 160⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t13 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t14 : FiniteInitTree4 := .split 2 ⟨false, 33, 160⟩ st_B0_6_t12 st_B0_6_t13

private theorem st_B0_6_ok14 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t14 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 33, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 160⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok12 st_B0_6_ok13

@[expose] def st_B0_6_t15 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ st_B0_6_t11 st_B0_6_t14

private theorem st_B0_6_ok15 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t15 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok11 st_B0_6_ok14

@[expose] def st_B0_6_t16 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ st_B0_6_t10 st_B0_6_t15

private theorem st_B0_6_ok16 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t16 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok10 st_B0_6_ok15

@[expose] def st_B0_6_t17 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ st_B0_6_t9 st_B0_6_t16

private theorem st_B0_6_ok17 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t17 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok9 st_B0_6_ok16

@[expose] def st_B0_6_t18 : FiniteInitTree4 := .split 2 ⟨false, 11, 80⟩ st_B0_6_t8 st_B0_6_t17

private theorem st_B0_6_ok18 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t18 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok8 st_B0_6_ok17

@[expose] def st_B0_6_t19 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ .leafOk .leafOk)

private theorem st_B0_6_ok19 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t19 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t20 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 11, 32⟩ (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_6_ok20 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t20 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t21 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 3 ⟨false, 116477, 250000⟩ .leafOk (.split 2 ⟨false, 99, 320⟩ .leafOk .leafOk))) .leafEmpty)

private theorem st_B0_6_ok21 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_6_t21 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t22 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 116477, 250000⟩ .leafEmpty (.split 2 ⟨false, 121, 320⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty)))))

private theorem st_B0_6_ok22 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_6_t22 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t23 : FiniteInitTree4 := .split 2 ⟨false, 11, 32⟩ st_B0_6_t21 st_B0_6_t22

private theorem st_B0_6_ok23 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_6_t23 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok21 st_B0_6_ok22

@[expose] def st_B0_6_t24 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ (.split 3 ⟨false, 122159, 250000⟩ .leafOk .leafOk) (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 99, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 99, 320⟩ .leafOk .leafOk))) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 122159, 250000⟩ .leafEmpty (.split 2 ⟨false, 99, 320⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty)))))

private theorem st_B0_6_ok24 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t24 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t25 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)

private theorem st_B0_6_ok25 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t25 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t26 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 247159, 500000⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty)))

private theorem st_B0_6_ok26 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t26 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t27 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 241477, 500000⟩ .leafEmpty (.split 2 ⟨false, 231, 640⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 231, 640⟩ .leafEmpty .leafOk) (.split 2 ⟨false, 231, 640⟩ .leafOk .leafOk))) .leafEmpty)

private theorem st_B0_6_ok27 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 121, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t27 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t28 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 253, 640⟩ .leafOk .leafOk) (.split 2 ⟨false, 253, 640⟩ .leafOk .leafOk))) .leafEmpty)

private theorem st_B0_6_ok28 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 121, 320⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t28 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t29 : FiniteInitTree4 := .split 2 ⟨false, 121, 320⟩ st_B0_6_t27 st_B0_6_t28

private theorem st_B0_6_ok29 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t29 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 121, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 121, 320⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok27 st_B0_6_ok28

@[expose] def st_B0_6_t30 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 247159, 500000⟩ (.split 2 ⟨false, 231, 640⟩ .leafOk .leafOk) .leafEmpty) (.split 3 ⟨false, 247159, 500000⟩ (.split 2 ⟨false, 231, 640⟩ (.split 1 ⟨false, 3292341, 16000000⟩ .leafEmpty .leafEmpty) .leafOk) .leafEmpty)) .leafEmpty)

private theorem st_B0_6_ok30 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 121, 320⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } st_B0_6_t30 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t31 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 247159, 500000⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 247159, 500000⟩ (.split 2 ⟨false, 253, 640⟩ .leafOk .leafOk) .leafEmpty)) .leafEmpty)

private theorem st_B0_6_ok31 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 121, 320⟩, gu := ⟨false, 33, 80⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } st_B0_6_t31 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t32 : FiniteInitTree4 := .split 2 ⟨false, 121, 320⟩ st_B0_6_t30 st_B0_6_t31

private theorem st_B0_6_ok32 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } st_B0_6_t32 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 121, 320⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 121, 320⟩, gu := ⟨false, 33, 80⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok30 st_B0_6_ok31

@[expose] def st_B0_6_t33 : FiniteInitTree4 := .split 3 ⟨false, 122159, 250000⟩ st_B0_6_t29 st_B0_6_t32

private theorem st_B0_6_ok33 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t33 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok29 st_B0_6_ok32

@[expose] def st_B0_6_t34 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_6_t26 st_B0_6_t33

private theorem st_B0_6_ok34 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t34 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok26 st_B0_6_ok33

@[expose] def st_B0_6_t35 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_6_t25 st_B0_6_t34

private theorem st_B0_6_ok35 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t35 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok25 st_B0_6_ok34

@[expose] def st_B0_6_t36 : FiniteInitTree4 := .split 2 ⟨false, 11, 32⟩ st_B0_6_t24 st_B0_6_t35

private theorem st_B0_6_ok36 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t36 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok24 st_B0_6_ok35

@[expose] def st_B0_6_t37 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ st_B0_6_t23 st_B0_6_t36

private theorem st_B0_6_ok37 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t37 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok23 st_B0_6_ok36

@[expose] def st_B0_6_t38 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ st_B0_6_t20 st_B0_6_t37

private theorem st_B0_6_ok38 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t38 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok20 st_B0_6_ok37

@[expose] def st_B0_6_t39 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ st_B0_6_t19 st_B0_6_t38

private theorem st_B0_6_ok39 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t39 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok19 st_B0_6_ok38

@[expose] def st_B0_6_t40 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_6_ok40 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t40 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t41 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 77, 160⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty)))

private theorem st_B0_6_ok41 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t41 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t42 : FiniteInitTree4 :=
  .leafOk

private theorem st_B0_6_ok42 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_6_t42 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t43 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 116477, 250000⟩ .leafEmpty (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 47159, 100000⟩ .leafEmpty (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty))))))))

private theorem st_B0_6_ok43 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_6_t43 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t44 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_6_t42 st_B0_6_t43

private theorem st_B0_6_ok44 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_6_t44 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok42 st_B0_6_ok43

@[expose] def st_B0_6_t45 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_6_ok45 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_6_t45 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t46 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_6_ok46 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_6_t46 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t47 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_6_ok47 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨116477, 250000⟩ } st_B0_6_t47 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t48 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 47159, 100000⟩ .leafEmpty (.split 2 ⟨false, 319, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty .leafEmpty)))))

private theorem st_B0_6_ok48 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ } st_B0_6_t48 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t49 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 47159, 100000⟩ .leafEmpty (.split 2 ⟨false, 341, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem st_B0_6_ok49 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ } st_B0_6_t49 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t50 : FiniteInitTree4 := .split 2 ⟨false, 33, 64⟩ st_B0_6_t48 st_B0_6_t49

private theorem st_B0_6_ok50 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ } st_B0_6_t50 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok48 st_B0_6_ok49

@[expose] def st_B0_6_t51 : FiniteInitTree4 := .split 3 ⟨false, 116477, 250000⟩ st_B0_6_t47 st_B0_6_t50

private theorem st_B0_6_ok51 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_6_t51 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨116477, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok47 st_B0_6_ok50

@[expose] def st_B0_6_t52 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_6_t46 st_B0_6_t51

private theorem st_B0_6_ok52 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_6_t52 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok46 st_B0_6_ok51

@[expose] def st_B0_6_t53 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_6_t45 st_B0_6_t52

private theorem st_B0_6_ok53 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_6_t53 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok45 st_B0_6_ok52

@[expose] def st_B0_6_t54 : FiniteInitTree4 := .split 2 ⟨false, 77, 160⟩ st_B0_6_t44 st_B0_6_t53

private theorem st_B0_6_ok54 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } st_B0_6_t54 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok44 st_B0_6_ok53

@[expose] def st_B0_6_t55 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)

private theorem st_B0_6_ok55 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t55 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t56 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_6_ok56 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t56 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t57 : FiniteInitTree4 :=
  (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)

private theorem st_B0_6_ok57 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t57 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t58 : FiniteInitTree4 :=
  (.split 3 ⟨false, 241477, 500000⟩ .leafEmpty (.split 2 ⟨false, 55, 128⟩ .leafEmpty (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)))

private theorem st_B0_6_ok58 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t58 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t59 : FiniteInitTree4 :=
  (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 55, 128⟩ .leafEmpty (.split 1 ⟨false, 759771, 3200000⟩ (.split 0 ⟨false, 35, 32⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 2 ⟨false, 55, 128⟩ .leafEmpty (.split 1 ⟨false, 759771, 3200000⟩ (.split 0 ⟨false, 35, 32⟩ .leafOk (.split 3 ⟨false, 97159, 200000⟩ .leafOk (.split 2 ⟨false, 561, 1280⟩ .leafOk .leafOk))) .leafEmpty)))

private theorem st_B0_6_ok59 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t59 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t60 : FiniteInitTree4 := .split 0 ⟨false, 87, 80⟩ st_B0_6_t58 st_B0_6_t59

private theorem st_B0_6_ok60 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t60 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok58 st_B0_6_ok59

@[expose] def st_B0_6_t61 : FiniteInitTree4 := .split 1 ⟨false, 1772799, 8000000⟩ st_B0_6_t57 st_B0_6_t60

private theorem st_B0_6_ok61 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t61 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok57 st_B0_6_ok60

@[expose] def st_B0_6_t62 : FiniteInitTree4 :=
  (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)

private theorem st_B0_6_ok62 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t62 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t63 : FiniteInitTree4 :=
  (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)))

private theorem st_B0_6_ok63 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t63 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t64 : FiniteInitTree4 :=
  (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ (.split 0 ⟨false, 35, 32⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty))

private theorem st_B0_6_ok64 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_6_t64 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t65 : FiniteInitTree4 :=
  (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ (.split 0 ⟨false, 35, 32⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ (.split 0 ⟨false, 35, 32⟩ .leafOk .leafOk) (.split 0 ⟨false, 35, 32⟩ .leafEmpty (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 121, 256⟩ .leafEmpty (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty)) .leafEmpty))))

private theorem st_B0_6_ok65 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t65 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t66 : FiniteInitTree4 := .split 3 ⟨false, 241477, 500000⟩ st_B0_6_t64 st_B0_6_t65

private theorem st_B0_6_ok66 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t66 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok64 st_B0_6_ok65

@[expose] def st_B0_6_t67 : FiniteInitTree4 := .split 0 ⟨false, 87, 80⟩ st_B0_6_t63 st_B0_6_t66

private theorem st_B0_6_ok67 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t67 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok63 st_B0_6_ok66

@[expose] def st_B0_6_t68 : FiniteInitTree4 := .split 1 ⟨false, 1772799, 8000000⟩ st_B0_6_t62 st_B0_6_t67

private theorem st_B0_6_ok68 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t68 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok62 st_B0_6_ok67

@[expose] def st_B0_6_t69 : FiniteInitTree4 := .split 2 ⟨false, 143, 320⟩ st_B0_6_t61 st_B0_6_t68

private theorem st_B0_6_ok69 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t69 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok61 st_B0_6_ok68

@[expose] def st_B0_6_t70 : FiniteInitTree4 :=
  (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk (.split 3 ⟨false, 247159, 500000⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty))

private theorem st_B0_6_ok70 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } st_B0_6_t70 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t71 : FiniteInitTree4 := .split 3 ⟨false, 122159, 250000⟩ st_B0_6_t69 st_B0_6_t70

private theorem st_B0_6_ok71 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t71 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok69 st_B0_6_ok70

@[expose] def st_B0_6_t72 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_6_t56 st_B0_6_t71

private theorem st_B0_6_ok72 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t72 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok56 st_B0_6_ok71

@[expose] def st_B0_6_t73 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_6_t55 st_B0_6_t72

private theorem st_B0_6_ok73 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t73 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok55 st_B0_6_ok72

@[expose] def st_B0_6_t74 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_6_ok74 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t74 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t75 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty))

private theorem st_B0_6_ok75 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t75 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t76 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_6_ok76 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t76 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t77 : FiniteInitTree4 :=
  (.split 2 ⟨false, 319, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty .leafEmpty))

private theorem st_B0_6_ok77 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_6_t77 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t78 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 3200000⟩ .leafOk (.split 0 ⟨false, 173, 160⟩ .leafEmpty (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 627, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty)) .leafEmpty)))

private theorem st_B0_6_ok78 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t78 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t79 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty (.split 0 ⟨false, 173, 160⟩ .leafEmpty (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 649, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty .leafEmpty)) .leafEmpty)))

private theorem st_B0_6_ok79 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t79 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t80 : FiniteInitTree4 := .split 2 ⟨false, 319, 640⟩ st_B0_6_t78 st_B0_6_t79

private theorem st_B0_6_ok80 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t80 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok78 st_B0_6_ok79

@[expose] def st_B0_6_t81 : FiniteInitTree4 := .split 3 ⟨false, 241477, 500000⟩ st_B0_6_t77 st_B0_6_t80

private theorem st_B0_6_ok81 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t81 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok77 st_B0_6_ok80

@[expose] def st_B0_6_t82 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 3200000⟩ .leafOk (.split 0 ⟨false, 35, 32⟩ (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 627, 1280⟩ .leafEmpty (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty))) (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 627, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty)))))

private theorem st_B0_6_ok82 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_6_t82 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t83 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_6_ok83 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_6_t83 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t84 : FiniteInitTree4 :=
  (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 649, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty .leafEmpty)))

private theorem st_B0_6_ok84 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨35, 32⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_6_t84 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t85 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_6_ok85 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨480113, 1000000⟩ } st_B0_6_t85 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t86 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk (.split 0 ⟨false, 351, 320⟩ .leafEmpty (.split 3 ⟨false, 963067, 2000000⟩ .leafEmpty (.split 2 ⟨false, 1287, 2560⟩ .leafEmpty (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)))))

private theorem st_B0_6_ok86 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨480113, 1000000⟩, mu := ⟨241477, 500000⟩ } st_B0_6_t86 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t87 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk (.split 0 ⟨false, 351, 320⟩ .leafEmpty (.split 3 ⟨false, 963067, 2000000⟩ .leafEmpty (.split 2 ⟨false, 1309, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)))))

private theorem st_B0_6_ok87 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨480113, 1000000⟩, mu := ⟨241477, 500000⟩ } st_B0_6_t87 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t88 : FiniteInitTree4 := .split 2 ⟨false, 649, 1280⟩ st_B0_6_t86 st_B0_6_t87

private theorem st_B0_6_ok88 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨480113, 1000000⟩, mu := ⟨241477, 500000⟩ } st_B0_6_t88 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨480113, 1000000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨480113, 1000000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok86 st_B0_6_ok87

@[expose] def st_B0_6_t89 : FiniteInitTree4 := .split 3 ⟨false, 480113, 1000000⟩ st_B0_6_t85 st_B0_6_t88

private theorem st_B0_6_ok89 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_6_t89 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨480113, 1000000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨480113, 1000000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok85 st_B0_6_ok88

@[expose] def st_B0_6_t90 : FiniteInitTree4 := .split 0 ⟨false, 35, 32⟩ st_B0_6_t84 st_B0_6_t89

private theorem st_B0_6_ok90 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_6_t90 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨35, 32⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok84 st_B0_6_ok89

@[expose] def st_B0_6_t91 : FiniteInitTree4 := .split 1 ⟨false, 759771, 3200000⟩ st_B0_6_t83 st_B0_6_t90

private theorem st_B0_6_ok91 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_6_t91 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok83 st_B0_6_ok90

@[expose] def st_B0_6_t92 : FiniteInitTree4 := .split 2 ⟨false, 319, 640⟩ st_B0_6_t82 st_B0_6_t91

private theorem st_B0_6_ok92 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_6_t92 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok82 st_B0_6_ok91

@[expose] def st_B0_6_t93 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 3200000⟩ .leafOk (.split 0 ⟨false, 35, 32⟩ (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 627, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 627, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty)) .leafEmpty)))

private theorem st_B0_6_ok93 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t93 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t94 : FiniteInitTree4 :=
  .leafOk

private theorem st_B0_6_ok94 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t94 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t95 : FiniteInitTree4 :=
  (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 649, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk (.split 0 ⟨false, 349, 320⟩ .leafEmpty (.split 3 ⟨false, 968749, 2000000⟩ .leafEmpty (.split 2 ⟨false, 1287, 2560⟩ .leafEmpty .leafOk)))) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk (.split 0 ⟨false, 349, 320⟩ .leafEmpty (.split 3 ⟨false, 968749, 2000000⟩ .leafEmpty (.split 2 ⟨false, 1309, 2560⟩ .leafOk .leafOk))))) .leafEmpty)

private theorem st_B0_6_ok95 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨35, 32⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t95 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t96 : FiniteInitTree4 :=
  .leafOk

private theorem st_B0_6_ok96 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 7850967, 32000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_6_t96 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t97 : FiniteInitTree4 :=
  (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1287, 2560⟩ .leafEmpty (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 1287, 2560⟩ .leafEmpty (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_6_ok97 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨351, 320⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_6_t97 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t98 : FiniteInitTree4 :=
  (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1287, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 1287, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_6_ok98 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨351, 320⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_6_t98 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t99 : FiniteInitTree4 := .split 0 ⟨false, 351, 320⟩ st_B0_6_t97 st_B0_6_t98

private theorem st_B0_6_ok99 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_6_t99 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨351, 320⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨351, 320⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok97 st_B0_6_ok98

@[expose] def st_B0_6_t100 : FiniteInitTree4 := .split 1 ⟨false, 7850967, 32000000⟩ st_B0_6_t96 st_B0_6_t99

private theorem st_B0_6_ok100 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_6_t100 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 7850967, 32000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok96 st_B0_6_ok99

@[expose] def st_B0_6_t101 : FiniteInitTree4 :=
  .leafOk

private theorem st_B0_6_ok101 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 7850967, 32000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_6_t101 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t102 : FiniteInitTree4 :=
  (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1309, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1309, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) .leafOk))

private theorem st_B0_6_ok102 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨351, 320⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_6_t102 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t103 : FiniteInitTree4 :=
  (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1309, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafOk)) (.split 2 ⟨false, 1309, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)))

private theorem st_B0_6_ok103 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨351, 320⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_6_t103 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t104 : FiniteInitTree4 := .split 0 ⟨false, 351, 320⟩ st_B0_6_t102 st_B0_6_t103

private theorem st_B0_6_ok104 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_6_t104 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨351, 320⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨351, 320⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok102 st_B0_6_ok103

@[expose] def st_B0_6_t105 : FiniteInitTree4 := .split 1 ⟨false, 7850967, 32000000⟩ st_B0_6_t101 st_B0_6_t104

private theorem st_B0_6_ok105 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_6_t105 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 7850967, 32000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok101 st_B0_6_ok104

@[expose] def st_B0_6_t106 : FiniteInitTree4 := .split 2 ⟨false, 649, 1280⟩ st_B0_6_t100 st_B0_6_t105

private theorem st_B0_6_ok106 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_6_t106 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok100 st_B0_6_ok105

@[expose] def st_B0_6_t107 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_6_ok107 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨97159, 200000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t107 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t108 : FiniteInitTree4 := .split 3 ⟨false, 97159, 200000⟩ st_B0_6_t106 st_B0_6_t107

private theorem st_B0_6_ok108 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t108 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨97159, 200000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok106 st_B0_6_ok107

@[expose] def st_B0_6_t109 : FiniteInitTree4 := .split 0 ⟨false, 35, 32⟩ st_B0_6_t95 st_B0_6_t108

private theorem st_B0_6_ok109 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t109 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨35, 32⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok95 st_B0_6_ok108

@[expose] def st_B0_6_t110 : FiniteInitTree4 := .split 1 ⟨false, 759771, 3200000⟩ st_B0_6_t94 st_B0_6_t109

private theorem st_B0_6_ok110 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t110 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok94 st_B0_6_ok109

@[expose] def st_B0_6_t111 : FiniteInitTree4 := .split 2 ⟨false, 319, 640⟩ st_B0_6_t93 st_B0_6_t110

private theorem st_B0_6_ok111 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t111 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok93 st_B0_6_ok110

@[expose] def st_B0_6_t112 : FiniteInitTree4 := .split 3 ⟨false, 241477, 500000⟩ st_B0_6_t92 st_B0_6_t111

private theorem st_B0_6_ok112 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t112 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok92 st_B0_6_ok111

@[expose] def st_B0_6_t113 : FiniteInitTree4 := .split 0 ⟨false, 87, 80⟩ st_B0_6_t81 st_B0_6_t112

private theorem st_B0_6_ok113 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t113 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok81 st_B0_6_ok112

@[expose] def st_B0_6_t114 : FiniteInitTree4 := .split 1 ⟨false, 1772799, 8000000⟩ st_B0_6_t76 st_B0_6_t113

private theorem st_B0_6_ok114 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t114 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok76 st_B0_6_ok113

@[expose] def st_B0_6_t115 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_6_ok115 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t115 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t116 : FiniteInitTree4 :=
  (.split 3 ⟨false, 241477, 500000⟩ .leafEmpty (.split 2 ⟨false, 341, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty .leafEmpty) .leafEmpty))

private theorem st_B0_6_ok116 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t116 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t117 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty (.split 0 ⟨false, 35, 32⟩ (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 671, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 671, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty (.split 0 ⟨false, 351, 320⟩ .leafEmpty (.split 3 ⟨false, 963067, 2000000⟩ .leafEmpty (.split 2 ⟨false, 1331, 2560⟩ .leafOk .leafOk)))) .leafEmpty))))

private theorem st_B0_6_ok117 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_6_t117 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t118 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_6_ok118 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 341, 640⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_6_t118 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t119 : FiniteInitTree4 := .split 2 ⟨false, 341, 640⟩ st_B0_6_t117 st_B0_6_t118

private theorem st_B0_6_ok119 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } st_B0_6_t119 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 341, 640⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok117 st_B0_6_ok118

@[expose] def st_B0_6_t120 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_6_ok120 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t120 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t121 : FiniteInitTree4 :=
  (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 671, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty (.split 0 ⟨false, 349, 320⟩ .leafEmpty .leafOk)) .leafEmpty) .leafEmpty)

private theorem st_B0_6_ok121 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨35, 32⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t121 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t122 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty (.split 0 ⟨false, 351, 320⟩ (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1331, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1331, 2560⟩ .leafOk .leafOk)) (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1331, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 1331, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15955191, 64000000⟩ .leafEmpty .leafEmpty)))))

private theorem st_B0_6_ok122 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 671, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_6_t122 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t123 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty (.split 0 ⟨false, 351, 320⟩ .leafEmpty (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1353, 2560⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 1353, 2560⟩ .leafOk .leafEmpty))))

private theorem st_B0_6_ok123 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 671, 1280⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_6_t123 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t124 : FiniteInitTree4 := .split 2 ⟨false, 671, 1280⟩ st_B0_6_t122 st_B0_6_t123

private theorem st_B0_6_ok124 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } st_B0_6_t124 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 671, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 671, 1280⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok122 st_B0_6_ok123

@[expose] def st_B0_6_t125 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_6_ok125 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨97159, 200000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t125 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t126 : FiniteInitTree4 := .split 3 ⟨false, 97159, 200000⟩ st_B0_6_t124 st_B0_6_t125

private theorem st_B0_6_ok126 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t126 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨97159, 200000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok124 st_B0_6_ok125

@[expose] def st_B0_6_t127 : FiniteInitTree4 := .split 0 ⟨false, 35, 32⟩ st_B0_6_t121 st_B0_6_t126

private theorem st_B0_6_ok127 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t127 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨35, 32⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok121 st_B0_6_ok126

@[expose] def st_B0_6_t128 : FiniteInitTree4 := .split 1 ⟨false, 759771, 3200000⟩ st_B0_6_t120 st_B0_6_t127

private theorem st_B0_6_ok128 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t128 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok120 st_B0_6_ok127

@[expose] def st_B0_6_t129 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_6_ok129 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 341, 640⟩, gu := ⟨false, 11, 20⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t129 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t130 : FiniteInitTree4 := .split 2 ⟨false, 341, 640⟩ st_B0_6_t128 st_B0_6_t129

private theorem st_B0_6_ok130 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t130 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 341, 640⟩, gu := ⟨false, 11, 20⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok128 st_B0_6_ok129

@[expose] def st_B0_6_t131 : FiniteInitTree4 := .split 3 ⟨false, 241477, 500000⟩ st_B0_6_t119 st_B0_6_t130

private theorem st_B0_6_ok131 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t131 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok119 st_B0_6_ok130

@[expose] def st_B0_6_t132 : FiniteInitTree4 := .split 0 ⟨false, 87, 80⟩ st_B0_6_t116 st_B0_6_t131

private theorem st_B0_6_ok132 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t132 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok116 st_B0_6_ok131

@[expose] def st_B0_6_t133 : FiniteInitTree4 := .split 1 ⟨false, 1772799, 8000000⟩ st_B0_6_t115 st_B0_6_t132

private theorem st_B0_6_ok133 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t133 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok115 st_B0_6_ok132

@[expose] def st_B0_6_t134 : FiniteInitTree4 := .split 2 ⟨false, 33, 64⟩ st_B0_6_t114 st_B0_6_t133

private theorem st_B0_6_ok134 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } st_B0_6_t134 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok114 st_B0_6_ok133

@[expose] def st_B0_6_t135 : FiniteInitTree4 :=
  (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty))

private theorem st_B0_6_ok135 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } st_B0_6_t135 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t136 : FiniteInitTree4 := .split 3 ⟨false, 122159, 250000⟩ st_B0_6_t134 st_B0_6_t135

private theorem st_B0_6_ok136 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t136 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok134 st_B0_6_ok135

@[expose] def st_B0_6_t137 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ st_B0_6_t75 st_B0_6_t136

private theorem st_B0_6_ok137 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t137 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok75 st_B0_6_ok136

@[expose] def st_B0_6_t138 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ st_B0_6_t74 st_B0_6_t137

private theorem st_B0_6_ok138 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t138 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok74 st_B0_6_ok137

@[expose] def st_B0_6_t139 : FiniteInitTree4 := .split 2 ⟨false, 77, 160⟩ st_B0_6_t73 st_B0_6_t138

private theorem st_B0_6_ok139 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } st_B0_6_t139 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok73 st_B0_6_ok138

@[expose] def st_B0_6_t140 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ st_B0_6_t54 st_B0_6_t139

private theorem st_B0_6_ok140 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t140 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok54 st_B0_6_ok139

@[expose] def st_B0_6_t141 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ st_B0_6_t41 st_B0_6_t140

private theorem st_B0_6_ok141 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t141 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok41 st_B0_6_ok140

@[expose] def st_B0_6_t142 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ st_B0_6_t40 st_B0_6_t141

private theorem st_B0_6_ok142 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t142 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok40 st_B0_6_ok141

@[expose] def st_B0_6_t143 : FiniteInitTree4 := .split 2 ⟨false, 33, 80⟩ st_B0_6_t39 st_B0_6_t142

private theorem st_B0_6_ok143 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t143 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok39 st_B0_6_ok142

@[expose] def st_B0_6_t144 : FiniteInitTree4 := .split 2 ⟨false, 11, 40⟩ st_B0_6_t18 st_B0_6_t143

private theorem st_B0_6_ok144 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t144 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok18 st_B0_6_ok143

@[expose] def st_B0_6_t145 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_B0_6_ok145 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 20⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t145 = true := by
  prawitz_kernel_rfl

@[expose] def st_B0_6_t146 : FiniteInitTree4 := .split 2 ⟨false, 11, 20⟩ st_B0_6_t144 st_B0_6_t145

private theorem st_B0_6_ok146 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t146 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 20⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok144 st_B0_6_ok145

@[expose] def st_B0_6_t147 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_B0_6_t7 st_B0_6_t146

private theorem st_B0_6_ok147 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t147 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok7 st_B0_6_ok146

@[expose] def st_B0_6_t148 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ st_B0_6_t6 st_B0_6_t147

private theorem st_B0_6_ok148 :
    checkInitTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1052499067018108718⟩, ⟨false, 1052499067018108719⟩⟩) (some ⟨false, 1063193889712863122⟩) hcS_B0 ⟨false, 1051746370684611092⟩ ⟨false, 1063041035379782345⟩ { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } st_B0_6_t148 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_B0_6_ok6 st_B0_6_ok147

@[expose] def st_B0_6 : FiniteInitStageSpec :=
  { rawIn := (some ⟨45644871, 50000000⟩), dIn := (some ⟨9221737, 10000000⟩), rawTarget := ⟨11403057, 12500000⟩, dTarget := ⟨5762757, 6250000⟩, tree := st_B0_6_t148 }

private theorem st_B0_6_ok :
    checkInitStage15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 hcS_B0 root_B0 (some ⟨45644871, 50000000⟩) (some ⟨9221737, 10000000⟩) st_B0_6 = some ((some ⟨11403057, 12500000⟩), (some ⟨5762757, 6250000⟩)) :=
  checkInitStage15To19_of_tree (by prawitz_kernel_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) st_B0_6_ok148 (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)

@[expose] def initChainB0_stages : List FiniteInitStageSpec := [st_B0_0, st_B0_1, st_B0_2, st_B0_3, st_B0_4, st_B0_5, st_B0_6]

theorem stages_B0_ok :
    checkInitStageList15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 hcS_B0
      root_B0 none none initChainB0_stages = some ((some ⟨11403057, 12500000⟩), (some ⟨5762757, 6250000⟩)) :=
  (checkInitStageList15To19_cons st_B0_0_ok (checkInitStageList15To19_cons st_B0_1_ok (checkInitStageList15To19_cons st_B0_2_ok (checkInitStageList15To19_cons st_B0_3_ok (checkInitStageList15To19_cons st_B0_4_ok (checkInitStageList15To19_cons st_B0_5_ok (checkInitStageList15To19_cons st_B0_6_ok checkInitStageList15To19_nil)))))))

end BerryEsseen.Data.Finite12To14.Floor14

end
