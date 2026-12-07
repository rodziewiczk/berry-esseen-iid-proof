module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def st_BN_0_t0 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_0_ok0 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_0_t0 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_0_t1 : FiniteInitTree4 :=
  (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 32⟩ .leafEmpty (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 207, 320⟩ .leafEmpty .leafOk) .leafEmpty))) .leafEmpty)

private theorem st_BN_0_ok1 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_0_t1 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_0_t2 : FiniteInitTree4 :=
  (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 32⟩ .leafEmpty (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 207, 320⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 207, 320⟩ .leafOk .leafOk) .leafEmpty))) .leafEmpty)

private theorem st_BN_0_ok2 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_0_t2 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_0_t3 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_0_t1 st_BN_0_t2

private theorem st_BN_0_ok3 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_0_t3 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_0_ok1 st_BN_0_ok2

@[expose] def st_BN_0_t4 : FiniteInitTree4 := .split 2 ⟨true, 69, 80⟩ st_BN_0_t0 st_BN_0_t3

private theorem st_BN_0_ok4 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_0_t4 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_0_ok0 st_BN_0_ok3

@[expose] def st_BN_0_t5 : FiniteInitTree4 :=
  (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 69, 160⟩ (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 161, 320⟩ .leafOk .leafOk) .leafOk)) .leafOk) .leafOk)

private theorem st_BN_0_ok5 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_0_t5 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_0_t6 : FiniteInitTree4 :=
  (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 69, 160⟩ (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 161, 320⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 161, 320⟩ .leafOk .leafOk) .leafOk)) .leafOk) .leafOk)

private theorem st_BN_0_ok6 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_0_t6 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_0_t7 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_0_t5 st_BN_0_t6

private theorem st_BN_0_ok7 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_0_t7 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_0_ok5 st_BN_0_ok6

@[expose] def st_BN_0_t8 : FiniteInitTree4 :=
  (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafOk .leafEmpty) .leafOk) (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafOk .leafEmpty) .leafOk))

private theorem st_BN_0_ok8 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_0_t8 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_0_t9 : FiniteInitTree4 := .split 2 ⟨true, 23, 80⟩ st_BN_0_t7 st_BN_0_t8

private theorem st_BN_0_ok9 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_0_t9 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_0_ok7 st_BN_0_ok8

@[expose] def st_BN_0_t10 : FiniteInitTree4 := .split 2 ⟨true, 23, 40⟩ st_BN_0_t4 st_BN_0_t9

private theorem st_BN_0_ok10 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_0_t10 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_0_ok4 st_BN_0_ok9

@[expose] def st_BN_0_t11 : FiniteInitTree4 :=
  (.split 2 ⟨true, 23, 40⟩ .leafEmpty (.split 2 ⟨true, 23, 80⟩ .leafEmpty (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨false, 307221, 2000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 2000000⟩ .leafOk .leafEmpty))))

private theorem st_BN_0_ok11 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_0_t11 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_0_t12 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_BN_0_t10 st_BN_0_t11

private theorem st_BN_0_ok12 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_0_t12 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_0_ok10 st_BN_0_ok11

@[expose] def st_BN_0_t13 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 40⟩ (.split 2 ⟨false, 23, 80⟩ .leafOk .leafEmpty) .leafEmpty)

private theorem st_BN_0_ok13 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_0_t13 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_0_t14 : FiniteInitTree4 :=
  (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨false, 307221, 2000000⟩ .leafOk (.split 2 ⟨false, 23, 160⟩ .leafEmpty (.split 3 ⟨false, 902173, 2000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ .leafOk .leafEmpty)))) (.split 1 ⟨false, 307221, 2000000⟩ .leafOk (.split 2 ⟨false, 23, 160⟩ .leafEmpty (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨false, 921663, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 4000000⟩ .leafOk .leafEmpty)))))

private theorem st_BN_0_ok14 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_0_t14 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_0_t15 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ .leafOk (.split 2 ⟨false, 69, 160⟩ (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨false, 921663, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 4000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨false, 921663, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 4000000⟩ .leafOk (.split 2 ⟨false, 161, 320⟩ .leafOk .leafOk)))))

private theorem st_BN_0_ok15 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_0_t15 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_0_t16 : FiniteInitTree4 :=
  .leafOk

private theorem st_BN_0_ok16 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_0_t16 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_0_t17 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 160⟩ (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨false, 921663, 4000000⟩ .leafOk (.split 2 ⟨false, 23, 64⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 921663, 4000000⟩ .leafOk (.split 2 ⟨false, 23, 64⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨false, 921663, 4000000⟩ .leafOk (.split 2 ⟨false, 161, 320⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 4000000⟩ .leafOk (.split 2 ⟨false, 161, 320⟩ .leafOk .leafOk))))

private theorem st_BN_0_ok17 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_0_t17 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_0_t18 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_0_t16 st_BN_0_t17

private theorem st_BN_0_ok18 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_0_t18 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_0_ok16 st_BN_0_ok17

@[expose] def st_BN_0_t19 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_0_t15 st_BN_0_t18

private theorem st_BN_0_ok19 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_0_t19 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_0_ok15 st_BN_0_ok18

@[expose] def st_BN_0_t20 : FiniteInitTree4 := .split 2 ⟨false, 23, 80⟩ st_BN_0_t14 st_BN_0_t19

private theorem st_BN_0_ok20 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_0_t20 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_0_ok14 st_BN_0_ok19

@[expose] def st_BN_0_t21 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ .leafEmpty (.split 2 ⟨false, 23, 32⟩ (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨false, 207, 320⟩ .leafOk .leafEmpty))) .leafEmpty))

private theorem st_BN_0_ok21 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_0_t21 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_0_t22 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ .leafEmpty (.split 2 ⟨false, 23, 32⟩ (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨false, 207, 320⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨false, 207, 320⟩ .leafOk .leafOk))) .leafEmpty))

private theorem st_BN_0_ok22 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_0_t22 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_0_t23 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_0_t21 st_BN_0_t22

private theorem st_BN_0_ok23 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_0_t23 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_0_ok21 st_BN_0_ok22

@[expose] def st_BN_0_t24 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_0_ok24 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 80⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_0_t24 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_0_t25 : FiniteInitTree4 := .split 2 ⟨false, 69, 80⟩ st_BN_0_t23 st_BN_0_t24

private theorem st_BN_0_ok25 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_0_t25 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 80⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_0_ok23 st_BN_0_ok24

@[expose] def st_BN_0_t26 : FiniteInitTree4 := .split 2 ⟨false, 23, 40⟩ st_BN_0_t20 st_BN_0_t25

private theorem st_BN_0_ok26 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_0_t26 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_0_ok20 st_BN_0_ok25

@[expose] def st_BN_0_t27 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_BN_0_t13 st_BN_0_t26

private theorem st_BN_0_ok27 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_0_t27 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_0_ok13 st_BN_0_ok26

@[expose] def st_BN_0_t28 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ st_BN_0_t12 st_BN_0_t27

private theorem st_BN_0_ok28 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN none none hcS_BN ⟨false, 2159493632200135701⟩ ⟨false, 2692130385432357131⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_0_t28 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_0_ok12 st_BN_0_ok27

@[expose] def st_BN_0 : FiniteInitStageSpec :=
  { rawIn := none, dIn := none, rawTarget := ⟨37461243, 20000000⟩, dTarget := ⟨233505089, 100000000⟩, tree := st_BN_0_t28 }

private theorem st_BN_0_ok :
    checkInitStage15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN hcS_BN root_BN none none st_BN_0 = some ((some ⟨37461243, 20000000⟩), (some ⟨233505089, 100000000⟩)) :=
  checkInitStage15To19_of_tree (by prawitz_kernel_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) st_BN_0_ok28 (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)

@[expose] def st_BN_1_t0 : FiniteInitTree4 :=
  (.split 2 ⟨true, 69, 80⟩ .leafEmpty (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 32⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 32⟩ .leafEmpty .leafOk) .leafEmpty)))

private theorem st_BN_1_ok0 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_1_t0 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t1 : FiniteInitTree4 :=
  (.split 2 ⟨true, 23, 80⟩ (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 69, 160⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 69, 160⟩ .leafOk .leafOk) .leafOk)) (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafOk .leafEmpty) .leafOk) (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafOk .leafEmpty) .leafOk)))

private theorem st_BN_1_ok1 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_1_t1 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t2 : FiniteInitTree4 := .split 2 ⟨true, 23, 40⟩ st_BN_1_t0 st_BN_1_t1

private theorem st_BN_1_ok2 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_1_t2 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok0 st_BN_1_ok1

@[expose] def st_BN_1_t3 : FiniteInitTree4 :=
  (.split 2 ⟨true, 23, 40⟩ .leafEmpty (.split 2 ⟨true, 23, 80⟩ .leafEmpty (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨false, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafOk .leafOk) .leafEmpty))))

private theorem st_BN_1_ok3 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_1_t3 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t4 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_BN_1_t2 st_BN_1_t3

private theorem st_BN_1_ok4 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_1_t4 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok2 st_BN_1_ok3

@[expose] def st_BN_1_t5 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 40⟩ (.split 2 ⟨false, 23, 80⟩ (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafOk)) .leafEmpty) .leafEmpty)

private theorem st_BN_1_ok5 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_1_t5 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t6 : FiniteInitTree4 :=
  (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨false, 307221, 2000000⟩ .leafOk (.split 2 ⟨false, 23, 160⟩ .leafEmpty (.split 3 ⟨false, 902173, 2000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ .leafOk .leafEmpty)))) (.split 1 ⟨false, 307221, 2000000⟩ .leafOk (.split 2 ⟨false, 23, 160⟩ .leafEmpty (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨false, 921663, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 4000000⟩ .leafOk .leafEmpty)))))

private theorem st_BN_1_ok6 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_1_t6 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t7 : FiniteInitTree4 :=
  .leafOk

private theorem st_BN_1_ok7 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_1_t7 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t8 : FiniteInitTree4 :=
  (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨false, 921663, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 4000000⟩ .leafOk .leafEmpty))

private theorem st_BN_1_ok8 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_1_t8 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t9 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ .leafOk .leafEmpty)

private theorem st_BN_1_ok9 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } st_BN_1_t9 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t10 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ .leafOk (.split 2 ⟨false, 161, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 69, 128⟩ .leafEmpty .leafOk))))))

private theorem st_BN_1_ok10 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_1_t10 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t11 : FiniteInitTree4 := .split 3 ⟨false, 902173, 2000000⟩ st_BN_1_t9 st_BN_1_t10

private theorem st_BN_1_ok11 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_1_t11 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok9 st_BN_1_ok10

@[expose] def st_BN_1_t12 : FiniteInitTree4 := .split 2 ⟨false, 69, 160⟩ st_BN_1_t8 st_BN_1_t11

private theorem st_BN_1_ok12 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_1_t12 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok8 st_BN_1_ok11

@[expose] def st_BN_1_t13 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_1_t7 st_BN_1_t12

private theorem st_BN_1_ok13 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_1_t13 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok7 st_BN_1_ok12

@[expose] def st_BN_1_t14 : FiniteInitTree4 :=
  .leafOk

private theorem st_BN_1_ok14 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_1_t14 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t15 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ .leafOk (.split 2 ⟨false, 23, 64⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1902173, 4000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty)))))

private theorem st_BN_1_ok15 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_1_t15 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t16 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ .leafOk (.split 2 ⟨false, 23, 64⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem st_BN_1_ok16 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_1_t16 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t17 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_1_t15 st_BN_1_t16

private theorem st_BN_1_ok17 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_1_t17 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok15 st_BN_1_ok16

@[expose] def st_BN_1_t18 : FiniteInitTree4 :=
  .leafOk

private theorem st_BN_1_ok18 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_1_t18 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t19 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty)))

private theorem st_BN_1_ok19 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_1_t19 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t20 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 69, 128⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 69, 128⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk))))

private theorem st_BN_1_ok20 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_1_t20 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t21 : FiniteInitTree4 := .split 2 ⟨false, 161, 320⟩ st_BN_1_t19 st_BN_1_t20

private theorem st_BN_1_ok21 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_1_t21 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok19 st_BN_1_ok20

@[expose] def st_BN_1_t22 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_1_t18 st_BN_1_t21

private theorem st_BN_1_ok22 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_1_t22 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok18 st_BN_1_ok21

@[expose] def st_BN_1_t23 : FiniteInitTree4 :=
  .leafOk

private theorem st_BN_1_ok23 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_1_t23 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t24 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 320⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty)))

private theorem st_BN_1_ok24 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_1_t24 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t25 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_1_t23 st_BN_1_t24

private theorem st_BN_1_ok25 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_1_t25 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok23 st_BN_1_ok24

@[expose] def st_BN_1_t26 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_1_t22 st_BN_1_t25

private theorem st_BN_1_ok26 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_1_t26 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok22 st_BN_1_ok25

@[expose] def st_BN_1_t27 : FiniteInitTree4 := .split 2 ⟨false, 69, 160⟩ st_BN_1_t17 st_BN_1_t26

private theorem st_BN_1_ok27 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_1_t27 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok17 st_BN_1_ok26

@[expose] def st_BN_1_t28 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_1_t14 st_BN_1_t27

private theorem st_BN_1_ok28 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_1_t28 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok14 st_BN_1_ok27

@[expose] def st_BN_1_t29 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_1_t13 st_BN_1_t28

private theorem st_BN_1_ok29 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_1_t29 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok13 st_BN_1_ok28

@[expose] def st_BN_1_t30 : FiniteInitTree4 := .split 2 ⟨false, 23, 80⟩ st_BN_1_t6 st_BN_1_t29

private theorem st_BN_1_ok30 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_1_t30 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok6 st_BN_1_ok29

@[expose] def st_BN_1_t31 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ .leafEmpty (.split 2 ⟨false, 23, 32⟩ (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨false, 207, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 391, 640⟩ .leafOk .leafOk)))) .leafEmpty))) .leafEmpty))

private theorem st_BN_1_ok31 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_1_t31 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t32 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_1_ok32 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_1_t32 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t33 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_1_ok33 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_1_t33 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t34 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 391, 640⟩ .leafOk .leafOk)) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 391, 640⟩ .leafOk .leafOk))))

private theorem st_BN_1_ok34 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_1_t34 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t35 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1902173, 4000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty (.split 2 ⟨false, 437, 640⟩ .leafOk .leafEmpty))))

private theorem st_BN_1_ok35 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_1_t35 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t36 : FiniteInitTree4 := .split 2 ⟨false, 207, 320⟩ st_BN_1_t34 st_BN_1_t35

private theorem st_BN_1_ok36 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_1_t36 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok34 st_BN_1_ok35

@[expose] def st_BN_1_t37 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_1_t33 st_BN_1_t36

private theorem st_BN_1_ok37 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_1_t37 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok33 st_BN_1_ok36

@[expose] def st_BN_1_t38 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨false, 207, 320⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem st_BN_1_ok38 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_1_t38 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t39 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_1_t37 st_BN_1_t38

private theorem st_BN_1_ok39 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_1_t39 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok37 st_BN_1_ok38

@[expose] def st_BN_1_t40 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_1_ok40 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_1_t40 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t41 : FiniteInitTree4 := .split 2 ⟨false, 23, 32⟩ st_BN_1_t39 st_BN_1_t40

private theorem st_BN_1_ok41 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_1_t41 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok39 st_BN_1_ok40

@[expose] def st_BN_1_t42 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_1_t32 st_BN_1_t41

private theorem st_BN_1_ok42 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_1_t42 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok32 st_BN_1_ok41

@[expose] def st_BN_1_t43 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_1_t31 st_BN_1_t42

private theorem st_BN_1_ok43 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_1_t43 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok31 st_BN_1_ok42

@[expose] def st_BN_1_t44 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_1_ok44 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 80⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_1_t44 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_1_t45 : FiniteInitTree4 := .split 2 ⟨false, 69, 80⟩ st_BN_1_t43 st_BN_1_t44

private theorem st_BN_1_ok45 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_1_t45 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 80⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok43 st_BN_1_ok44

@[expose] def st_BN_1_t46 : FiniteInitTree4 := .split 2 ⟨false, 23, 40⟩ st_BN_1_t30 st_BN_1_t45

private theorem st_BN_1_ok46 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_1_t46 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok30 st_BN_1_ok45

@[expose] def st_BN_1_t47 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_BN_1_t5 st_BN_1_t46

private theorem st_BN_1_ok47 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_1_t47 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok5 st_BN_1_ok46

@[expose] def st_BN_1_t48 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ st_BN_1_t4 st_BN_1_t47

private theorem st_BN_1_ok48 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 2159493632200135701⟩, ⟨false, 2159493632200135702⟩⟩) (some ⟨false, 2692130385432357132⟩) hcS_BN ⟨false, 1602774043531289010⟩ ⟨false, 1899497704177063244⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_1_t48 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_1_ok4 st_BN_1_ok47

@[expose] def st_BN_1 : FiniteInitStageSpec :=
  { rawIn := (some ⟨37461243, 20000000⟩), dIn := (some ⟨233505089, 100000000⟩), rawTarget := ⟨17377311, 12500000⟩, dTarget := ⟨164755163, 100000000⟩, tree := st_BN_1_t48 }

private theorem st_BN_1_ok :
    checkInitStage15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN hcS_BN root_BN (some ⟨37461243, 20000000⟩) (some ⟨233505089, 100000000⟩) st_BN_1 = some ((some ⟨17377311, 12500000⟩), (some ⟨164755163, 100000000⟩)) :=
  checkInitStage15To19_of_tree (by prawitz_kernel_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) st_BN_1_ok48 (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)

@[expose] def st_BN_2_t0 : FiniteInitTree4 :=
  (.split 2 ⟨true, 69, 80⟩ .leafEmpty (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 32⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 32⟩ .leafEmpty .leafOk) .leafEmpty)))

private theorem st_BN_2_ok0 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_2_t0 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t1 : FiniteInitTree4 :=
  (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 69, 160⟩ .leafOk .leafOk) (.split 2 ⟨true, 69, 160⟩ .leafEmpty .leafOk)) (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 69, 160⟩ .leafOk .leafOk) (.split 2 ⟨true, 69, 160⟩ .leafOk .leafOk)))

private theorem st_BN_2_ok1 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_2_t1 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t2 : FiniteInitTree4 :=
  (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafOk .leafEmpty) (.split 2 ⟨true, 23, 160⟩ .leafOk .leafOk)) (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafOk .leafEmpty) (.split 2 ⟨true, 23, 160⟩ .leafOk .leafOk)))

private theorem st_BN_2_ok2 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_2_t2 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t3 : FiniteInitTree4 := .split 2 ⟨true, 23, 80⟩ st_BN_2_t1 st_BN_2_t2

private theorem st_BN_2_ok3 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_2_t3 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok1 st_BN_2_ok2

@[expose] def st_BN_2_t4 : FiniteInitTree4 := .split 2 ⟨true, 23, 40⟩ st_BN_2_t0 st_BN_2_t3

private theorem st_BN_2_ok4 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_2_t4 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok0 st_BN_2_ok3

@[expose] def st_BN_2_t5 : FiniteInitTree4 :=
  (.split 2 ⟨true, 23, 40⟩ .leafEmpty (.split 2 ⟨true, 23, 80⟩ .leafEmpty (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨false, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ (.split 3 ⟨false, 967391, 2000000⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 967391, 2000000⟩ .leafOk (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty))) .leafEmpty))))

private theorem st_BN_2_ok5 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_2_t5 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t6 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_BN_2_t4 st_BN_2_t5

private theorem st_BN_2_ok6 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_2_t6 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok4 st_BN_2_ok5

@[expose] def st_BN_2_t7 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 40⟩ (.split 2 ⟨false, 23, 80⟩ (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafOk)) .leafEmpty) .leafEmpty)

private theorem st_BN_2_ok7 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_2_t7 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t8 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 2 ⟨false, 23, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 23, 160⟩ .leafEmpty (.split 3 ⟨false, 902173, 2000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty))))

private theorem st_BN_2_ok8 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_2_t8 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t9 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 160⟩ .leafOk .leafOk)

private theorem st_BN_2_ok9 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t9 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t10 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_2_ok10 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t10 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t11 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty)

private theorem st_BN_2_ok11 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t11 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t12 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)

private theorem st_BN_2_ok12 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t12 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t13 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_2_t11 st_BN_2_t12

private theorem st_BN_2_ok13 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t13 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok11 st_BN_2_ok12

@[expose] def st_BN_2_t14 : FiniteInitTree4 := .split 2 ⟨false, 23, 160⟩ st_BN_2_t10 st_BN_2_t13

private theorem st_BN_2_ok14 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t14 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok10 st_BN_2_ok13

@[expose] def st_BN_2_t15 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_2_t9 st_BN_2_t14

private theorem st_BN_2_ok15 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t15 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok9 st_BN_2_ok14

@[expose] def st_BN_2_t16 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_2_t8 st_BN_2_t15

private theorem st_BN_2_ok16 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_2_t16 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok8 st_BN_2_ok15

@[expose] def st_BN_2_t17 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 160⟩ .leafOk .leafEmpty)

private theorem st_BN_2_ok17 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_2_t17 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t18 : FiniteInitTree4 :=
  (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk) .leafOk) .leafEmpty) (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) .leafEmpty))

private theorem st_BN_2_ok18 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_2_t18 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t19 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 161, 320⟩ .leafOk .leafEmpty) .leafEmpty)

private theorem st_BN_2_ok19 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } st_BN_2_t19 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t20 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 320⟩ .leafOk .leafOk)

private theorem st_BN_2_ok20 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_2_t20 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t21 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafEmpty .leafOk) .leafEmpty)))

private theorem st_BN_2_ok21 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_2_t21 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t22 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 69, 128⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))))))

private theorem st_BN_2_ok22 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_2_t22 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t23 : FiniteInitTree4 := .split 2 ⟨false, 161, 320⟩ st_BN_2_t21 st_BN_2_t22

private theorem st_BN_2_ok23 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_2_t23 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok21 st_BN_2_ok22

@[expose] def st_BN_2_t24 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_2_t20 st_BN_2_t23

private theorem st_BN_2_ok24 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_2_t24 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok20 st_BN_2_ok23

@[expose] def st_BN_2_t25 : FiniteInitTree4 := .split 3 ⟨false, 902173, 2000000⟩ st_BN_2_t19 st_BN_2_t24

private theorem st_BN_2_ok25 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_2_t25 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok19 st_BN_2_ok24

@[expose] def st_BN_2_t26 : FiniteInitTree4 := .split 2 ⟨false, 69, 160⟩ st_BN_2_t18 st_BN_2_t25

private theorem st_BN_2_ok26 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_2_t26 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok18 st_BN_2_ok25

@[expose] def st_BN_2_t27 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_2_t17 st_BN_2_t26

private theorem st_BN_2_ok27 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_2_t27 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok17 st_BN_2_ok26

@[expose] def st_BN_2_t28 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 160⟩ .leafOk .leafOk)

private theorem st_BN_2_ok28 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t28 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t29 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) (.split 2 ⟨false, 23, 64⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1902173, 4000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 253, 640⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk)) .leafEmpty)))))

private theorem st_BN_2_ok29 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t29 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t30 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 1967391, 4000000⟩ .leafOk (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))

private theorem st_BN_2_ok30 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t30 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t31 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)))

private theorem st_BN_2_ok31 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t31 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t32 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_2_t30 st_BN_2_t31

private theorem st_BN_2_ok32 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t32 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok30 st_BN_2_ok31

@[expose] def st_BN_2_t33 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_2_t29 st_BN_2_t32

private theorem st_BN_2_ok33 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t33 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok29 st_BN_2_ok32

@[expose] def st_BN_2_t34 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 320⟩ .leafOk .leafOk)

private theorem st_BN_2_ok34 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t34 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t35 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty)) (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty)))

private theorem st_BN_2_ok35 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t35 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t36 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 69, 128⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty))))))

private theorem st_BN_2_ok36 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t36 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t37 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 69, 128⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))))

private theorem st_BN_2_ok37 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_2_t37 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t38 : FiniteInitTree4 :=
  .leafOk

private theorem st_BN_2_ok38 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t38 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t39 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty)))

private theorem st_BN_2_ok39 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t39 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t40 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))

private theorem st_BN_2_ok40 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t40 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t41 : FiniteInitTree4 := .split 2 ⟨false, 69, 128⟩ st_BN_2_t39 st_BN_2_t40

private theorem st_BN_2_ok41 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t41 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok39 st_BN_2_ok40

@[expose] def st_BN_2_t42 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 8000000⟩ st_BN_2_t38 st_BN_2_t41

private theorem st_BN_2_ok42 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t42 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok38 st_BN_2_ok41

@[expose] def st_BN_2_t43 : FiniteInitTree4 := .split 3 ⟨false, 1902173, 4000000⟩ st_BN_2_t37 st_BN_2_t42

private theorem st_BN_2_ok43 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t43 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok37 st_BN_2_ok42

@[expose] def st_BN_2_t44 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ st_BN_2_t36 st_BN_2_t43

private theorem st_BN_2_ok44 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t44 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok36 st_BN_2_ok43

@[expose] def st_BN_2_t45 : FiniteInitTree4 := .split 2 ⟨false, 161, 320⟩ st_BN_2_t35 st_BN_2_t44

private theorem st_BN_2_ok45 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t45 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok35 st_BN_2_ok44

@[expose] def st_BN_2_t46 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_2_t34 st_BN_2_t45

private theorem st_BN_2_ok46 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t46 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok34 st_BN_2_ok45

@[expose] def st_BN_2_t47 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 320⟩ .leafOk .leafOk)

private theorem st_BN_2_ok47 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t47 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t48 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty))

private theorem st_BN_2_ok48 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t48 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t49 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty))

private theorem st_BN_2_ok49 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t49 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t50 : FiniteInitTree4 := .split 2 ⟨false, 161, 320⟩ st_BN_2_t48 st_BN_2_t49

private theorem st_BN_2_ok50 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t50 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok48 st_BN_2_ok49

@[expose] def st_BN_2_t51 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_2_t47 st_BN_2_t50

private theorem st_BN_2_ok51 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t51 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok47 st_BN_2_ok50

@[expose] def st_BN_2_t52 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_2_t46 st_BN_2_t51

private theorem st_BN_2_ok52 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t52 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok46 st_BN_2_ok51

@[expose] def st_BN_2_t53 : FiniteInitTree4 := .split 2 ⟨false, 69, 160⟩ st_BN_2_t33 st_BN_2_t52

private theorem st_BN_2_ok53 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t53 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok33 st_BN_2_ok52

@[expose] def st_BN_2_t54 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_2_t28 st_BN_2_t53

private theorem st_BN_2_ok54 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t54 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok28 st_BN_2_ok53

@[expose] def st_BN_2_t55 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_2_t27 st_BN_2_t54

private theorem st_BN_2_ok55 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_2_t55 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok27 st_BN_2_ok54

@[expose] def st_BN_2_t56 : FiniteInitTree4 := .split 2 ⟨false, 23, 80⟩ st_BN_2_t16 st_BN_2_t55

private theorem st_BN_2_ok56 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_2_t56 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok16 st_BN_2_ok55

@[expose] def st_BN_2_t57 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_2_ok57 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_2_t57 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t58 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty .leafEmpty)

private theorem st_BN_2_ok58 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } st_BN_2_t58 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t59 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨false, 207, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 391, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk))))) .leafEmpty))

private theorem st_BN_2_ok59 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_2_t59 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t60 : FiniteInitTree4 := .split 3 ⟨false, 902173, 2000000⟩ st_BN_2_t58 st_BN_2_t59

private theorem st_BN_2_ok60 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_2_t60 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok58 st_BN_2_ok59

@[expose] def st_BN_2_t61 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_2_ok61 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_2_t61 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t62 : FiniteInitTree4 := .split 2 ⟨false, 23, 32⟩ st_BN_2_t60 st_BN_2_t61

private theorem st_BN_2_ok62 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_2_t62 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok60 st_BN_2_ok61

@[expose] def st_BN_2_t63 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_2_t57 st_BN_2_t62

private theorem st_BN_2_ok63 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_2_t63 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok57 st_BN_2_ok62

@[expose] def st_BN_2_t64 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_2_ok64 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t64 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t65 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_2_ok65 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t65 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t66 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty (.split 2 ⟨false, 391, 640⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk) .leafOk)))

private theorem st_BN_2_ok66 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t66 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t67 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 391, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 91, 80⟩ .leafOk (.split 3 ⟨false, 3771737, 8000000⟩ .leafOk .leafOk))))

private theorem st_BN_2_ok67 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_2_t67 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t68 : FiniteInitTree4 :=
  .leafOk

private theorem st_BN_2_ok68 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t68 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t69 : FiniteInitTree4 :=
  (.split 2 ⟨false, 391, 640⟩ (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ .leafOk (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 91, 80⟩ .leafOk (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty))))

private theorem st_BN_2_ok69 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t69 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t70 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 8000000⟩ st_BN_2_t68 st_BN_2_t69

private theorem st_BN_2_ok70 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t70 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok68 st_BN_2_ok69

@[expose] def st_BN_2_t71 : FiniteInitTree4 := .split 3 ⟨false, 1902173, 4000000⟩ st_BN_2_t67 st_BN_2_t70

private theorem st_BN_2_ok71 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t71 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok67 st_BN_2_ok70

@[expose] def st_BN_2_t72 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ st_BN_2_t66 st_BN_2_t71

private theorem st_BN_2_ok72 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t72 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok66 st_BN_2_ok71

@[expose] def st_BN_2_t73 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1902173, 4000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty (.split 2 ⟨false, 437, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk) .leafEmpty))))

private theorem st_BN_2_ok73 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t73 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t74 : FiniteInitTree4 := .split 2 ⟨false, 207, 320⟩ st_BN_2_t72 st_BN_2_t73

private theorem st_BN_2_ok74 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t74 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok72 st_BN_2_ok73

@[expose] def st_BN_2_t75 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_2_t65 st_BN_2_t74

private theorem st_BN_2_ok75 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_2_t75 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok65 st_BN_2_ok74

@[expose] def st_BN_2_t76 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨false, 207, 320⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem st_BN_2_ok76 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t76 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t77 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_2_t75 st_BN_2_t76

private theorem st_BN_2_ok77 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t77 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok75 st_BN_2_ok76

@[expose] def st_BN_2_t78 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_2_ok78 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t78 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t79 : FiniteInitTree4 := .split 2 ⟨false, 23, 32⟩ st_BN_2_t77 st_BN_2_t78

private theorem st_BN_2_ok79 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t79 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok77 st_BN_2_ok78

@[expose] def st_BN_2_t80 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_2_t64 st_BN_2_t79

private theorem st_BN_2_ok80 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_2_t80 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok64 st_BN_2_ok79

@[expose] def st_BN_2_t81 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_2_t63 st_BN_2_t80

private theorem st_BN_2_ok81 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_2_t81 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok63 st_BN_2_ok80

@[expose] def st_BN_2_t82 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_2_ok82 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 80⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_2_t82 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_2_t83 : FiniteInitTree4 := .split 2 ⟨false, 69, 80⟩ st_BN_2_t81 st_BN_2_t82

private theorem st_BN_2_ok83 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_2_t83 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 80⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok81 st_BN_2_ok82

@[expose] def st_BN_2_t84 : FiniteInitTree4 := .split 2 ⟨false, 23, 40⟩ st_BN_2_t56 st_BN_2_t83

private theorem st_BN_2_ok84 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_2_t84 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok56 st_BN_2_ok83

@[expose] def st_BN_2_t85 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_BN_2_t7 st_BN_2_t84

private theorem st_BN_2_ok85 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_2_t85 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok7 st_BN_2_ok84

@[expose] def st_BN_2_t86 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ st_BN_2_t6 st_BN_2_t85

private theorem st_BN_2_ok86 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1602774043531289010⟩, ⟨false, 1602774043531289011⟩⟩) (some ⟨false, 1899497704177063245⟩) hcS_BN ⟨false, 1417254515804379562⟩ ⟨false, 1675718326439979980⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_2_t86 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_2_ok6 st_BN_2_ok85

@[expose] def st_BN_2 : FiniteInitStageSpec :=
  { rawIn := (some ⟨17377311, 12500000⟩), dIn := (some ⟨164755163, 100000000⟩), rawTarget := ⟨61463617, 50000000⟩, dTarget := ⟨36336349, 25000000⟩, tree := st_BN_2_t86 }

private theorem st_BN_2_ok :
    checkInitStage15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN hcS_BN root_BN (some ⟨17377311, 12500000⟩) (some ⟨164755163, 100000000⟩) st_BN_2 = some ((some ⟨61463617, 50000000⟩), (some ⟨36336349, 25000000⟩)) :=
  checkInitStage15To19_of_tree (by prawitz_kernel_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) st_BN_2_ok86 (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)

@[expose] def st_BN_3_t0 : FiniteInitTree4 :=
  (.split 2 ⟨true, 69, 80⟩ .leafEmpty (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 32⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 32⟩ .leafEmpty .leafOk) .leafEmpty)))

private theorem st_BN_3_ok0 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t0 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t1 : FiniteInitTree4 :=
  (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 69, 160⟩ .leafOk .leafOk) (.split 2 ⟨true, 69, 160⟩ .leafEmpty .leafOk)) (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 69, 160⟩ .leafOk .leafOk) (.split 2 ⟨true, 69, 160⟩ .leafOk .leafOk)))

private theorem st_BN_3_ok1 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t1 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t2 : FiniteInitTree4 :=
  (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafOk .leafEmpty) (.split 2 ⟨true, 23, 160⟩ .leafOk .leafOk)) (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafOk .leafEmpty) (.split 2 ⟨true, 23, 160⟩ .leafOk .leafOk)))

private theorem st_BN_3_ok2 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t2 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t3 : FiniteInitTree4 := .split 2 ⟨true, 23, 80⟩ st_BN_3_t1 st_BN_3_t2

private theorem st_BN_3_ok3 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t3 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok1 st_BN_3_ok2

@[expose] def st_BN_3_t4 : FiniteInitTree4 := .split 2 ⟨true, 23, 40⟩ st_BN_3_t0 st_BN_3_t3

private theorem st_BN_3_ok4 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t4 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok0 st_BN_3_ok3

@[expose] def st_BN_3_t5 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_3_ok5 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t5 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t6 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_3_ok6 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t6 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t7 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafEmpty (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty))) .leafEmpty)

private theorem st_BN_3_ok7 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t7 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t8 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ (.split 3 ⟨false, 967391, 2000000⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty))) .leafEmpty)

private theorem st_BN_3_ok8 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t8 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t9 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_3_t7 st_BN_3_t8

private theorem st_BN_3_ok9 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t9 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok7 st_BN_3_ok8

@[expose] def st_BN_3_t10 : FiniteInitTree4 := .split 2 ⟨true, 23, 80⟩ st_BN_3_t6 st_BN_3_t9

private theorem st_BN_3_ok10 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t10 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok6 st_BN_3_ok9

@[expose] def st_BN_3_t11 : FiniteInitTree4 := .split 2 ⟨true, 23, 40⟩ st_BN_3_t5 st_BN_3_t10

private theorem st_BN_3_ok11 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t11 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok5 st_BN_3_ok10

@[expose] def st_BN_3_t12 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_BN_3_t4 st_BN_3_t11

private theorem st_BN_3_ok12 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t12 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok4 st_BN_3_ok11

@[expose] def st_BN_3_t13 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 40⟩ (.split 2 ⟨false, 23, 80⟩ (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafOk)) .leafEmpty) .leafEmpty)

private theorem st_BN_3_ok13 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t13 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t14 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 2 ⟨false, 23, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 23, 160⟩ .leafEmpty (.split 3 ⟨false, 902173, 2000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty))))

private theorem st_BN_3_ok14 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t14 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t15 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 160⟩ .leafOk .leafOk)

private theorem st_BN_3_ok15 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t15 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t16 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_3_ok16 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t16 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t17 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty)

private theorem st_BN_3_ok17 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t17 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t18 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)

private theorem st_BN_3_ok18 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t18 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t19 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_3_t17 st_BN_3_t18

private theorem st_BN_3_ok19 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t19 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok17 st_BN_3_ok18

@[expose] def st_BN_3_t20 : FiniteInitTree4 := .split 2 ⟨false, 23, 160⟩ st_BN_3_t16 st_BN_3_t19

private theorem st_BN_3_ok20 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t20 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok16 st_BN_3_ok19

@[expose] def st_BN_3_t21 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_3_t15 st_BN_3_t20

private theorem st_BN_3_ok21 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t21 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok15 st_BN_3_ok20

@[expose] def st_BN_3_t22 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_3_t14 st_BN_3_t21

private theorem st_BN_3_ok22 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t22 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok14 st_BN_3_ok21

@[expose] def st_BN_3_t23 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 160⟩ .leafOk .leafEmpty)

private theorem st_BN_3_ok23 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t23 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t24 : FiniteInitTree4 :=
  (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) .leafEmpty))

private theorem st_BN_3_ok24 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t24 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t25 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 161, 320⟩ .leafOk .leafEmpty) .leafEmpty)

private theorem st_BN_3_ok25 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } st_BN_3_t25 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t26 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 320⟩ .leafOk .leafOk)

private theorem st_BN_3_ok26 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t26 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t27 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafEmpty .leafOk) .leafEmpty)))

private theorem st_BN_3_ok27 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t27 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t28 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk) (.split 2 ⟨false, 69, 128⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))))))

private theorem st_BN_3_ok28 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t28 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t29 : FiniteInitTree4 := .split 2 ⟨false, 161, 320⟩ st_BN_3_t27 st_BN_3_t28

private theorem st_BN_3_ok29 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t29 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok27 st_BN_3_ok28

@[expose] def st_BN_3_t30 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_3_t26 st_BN_3_t29

private theorem st_BN_3_ok30 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t30 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok26 st_BN_3_ok29

@[expose] def st_BN_3_t31 : FiniteInitTree4 := .split 3 ⟨false, 902173, 2000000⟩ st_BN_3_t25 st_BN_3_t30

private theorem st_BN_3_ok31 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t31 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok25 st_BN_3_ok30

@[expose] def st_BN_3_t32 : FiniteInitTree4 := .split 2 ⟨false, 69, 160⟩ st_BN_3_t24 st_BN_3_t31

private theorem st_BN_3_ok32 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t32 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok24 st_BN_3_ok31

@[expose] def st_BN_3_t33 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_3_t23 st_BN_3_t32

private theorem st_BN_3_ok33 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t33 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok23 st_BN_3_ok32

@[expose] def st_BN_3_t34 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 160⟩ .leafOk .leafOk)

private theorem st_BN_3_ok34 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t34 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t35 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))

private theorem st_BN_3_ok35 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t35 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t36 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1902173, 4000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 253, 640⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 767391, 1600000⟩ .leafOk (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafEmpty)))) .leafEmpty))))

private theorem st_BN_3_ok36 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t36 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t37 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_3_t35 st_BN_3_t36

private theorem st_BN_3_ok37 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t37 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok35 st_BN_3_ok36

@[expose] def st_BN_3_t38 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))

private theorem st_BN_3_ok38 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t38 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t39 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)))

private theorem st_BN_3_ok39 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t39 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t40 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_3_t38 st_BN_3_t39

private theorem st_BN_3_ok40 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t40 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok38 st_BN_3_ok39

@[expose] def st_BN_3_t41 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_3_t37 st_BN_3_t40

private theorem st_BN_3_ok41 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t41 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok37 st_BN_3_ok40

@[expose] def st_BN_3_t42 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 320⟩ .leafOk .leafOk)

private theorem st_BN_3_ok42 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t42 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t43 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty))

private theorem st_BN_3_ok43 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t43 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t44 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafOk) .leafEmpty))

private theorem st_BN_3_ok44 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t44 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t45 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ st_BN_3_t43 st_BN_3_t44

private theorem st_BN_3_ok45 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t45 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok43 st_BN_3_ok44

@[expose] def st_BN_3_t46 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 69, 128⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty))))))

private theorem st_BN_3_ok46 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t46 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t47 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk) (.split 2 ⟨false, 69, 128⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))))

private theorem st_BN_3_ok47 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_3_t47 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t48 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk)

private theorem st_BN_3_ok48 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t48 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t49 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty)))

private theorem st_BN_3_ok49 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t49 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t50 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))

private theorem st_BN_3_ok50 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t50 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t51 : FiniteInitTree4 := .split 2 ⟨false, 69, 128⟩ st_BN_3_t49 st_BN_3_t50

private theorem st_BN_3_ok51 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t51 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok49 st_BN_3_ok50

@[expose] def st_BN_3_t52 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 8000000⟩ st_BN_3_t48 st_BN_3_t51

private theorem st_BN_3_ok52 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t52 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok48 st_BN_3_ok51

@[expose] def st_BN_3_t53 : FiniteInitTree4 := .split 3 ⟨false, 1902173, 4000000⟩ st_BN_3_t47 st_BN_3_t52

private theorem st_BN_3_ok53 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t53 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok47 st_BN_3_ok52

@[expose] def st_BN_3_t54 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ st_BN_3_t46 st_BN_3_t53

private theorem st_BN_3_ok54 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t54 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok46 st_BN_3_ok53

@[expose] def st_BN_3_t55 : FiniteInitTree4 := .split 2 ⟨false, 161, 320⟩ st_BN_3_t45 st_BN_3_t54

private theorem st_BN_3_ok55 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t55 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok45 st_BN_3_ok54

@[expose] def st_BN_3_t56 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_3_t42 st_BN_3_t55

private theorem st_BN_3_ok56 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t56 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok42 st_BN_3_ok55

@[expose] def st_BN_3_t57 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafOk)

private theorem st_BN_3_ok57 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t57 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t58 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafOk) .leafEmpty) .leafEmpty))

private theorem st_BN_3_ok58 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t58 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t59 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty))

private theorem st_BN_3_ok59 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t59 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t60 : FiniteInitTree4 := .split 2 ⟨false, 161, 320⟩ st_BN_3_t58 st_BN_3_t59

private theorem st_BN_3_ok60 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t60 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok58 st_BN_3_ok59

@[expose] def st_BN_3_t61 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_3_t57 st_BN_3_t60

private theorem st_BN_3_ok61 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t61 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok57 st_BN_3_ok60

@[expose] def st_BN_3_t62 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_3_t56 st_BN_3_t61

private theorem st_BN_3_ok62 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t62 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok56 st_BN_3_ok61

@[expose] def st_BN_3_t63 : FiniteInitTree4 := .split 2 ⟨false, 69, 160⟩ st_BN_3_t41 st_BN_3_t62

private theorem st_BN_3_ok63 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t63 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok41 st_BN_3_ok62

@[expose] def st_BN_3_t64 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_3_t34 st_BN_3_t63

private theorem st_BN_3_ok64 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t64 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok34 st_BN_3_ok63

@[expose] def st_BN_3_t65 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_3_t33 st_BN_3_t64

private theorem st_BN_3_ok65 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t65 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok33 st_BN_3_ok64

@[expose] def st_BN_3_t66 : FiniteInitTree4 := .split 2 ⟨false, 23, 80⟩ st_BN_3_t22 st_BN_3_t65

private theorem st_BN_3_ok66 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t66 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok22 st_BN_3_ok65

@[expose] def st_BN_3_t67 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_3_ok67 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t67 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t68 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty .leafEmpty)

private theorem st_BN_3_ok68 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } st_BN_3_t68 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t69 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_3_ok69 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t69 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t70 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 391, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty)))))))

private theorem st_BN_3_ok70 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t70 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t71 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_3_ok71 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t71 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t72 : FiniteInitTree4 := .split 2 ⟨false, 207, 320⟩ st_BN_3_t70 st_BN_3_t71

private theorem st_BN_3_ok72 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t72 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok70 st_BN_3_ok71

@[expose] def st_BN_3_t73 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_3_t69 st_BN_3_t72

private theorem st_BN_3_ok73 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t73 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok69 st_BN_3_ok72

@[expose] def st_BN_3_t74 : FiniteInitTree4 := .split 3 ⟨false, 902173, 2000000⟩ st_BN_3_t68 st_BN_3_t73

private theorem st_BN_3_ok74 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t74 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok68 st_BN_3_ok73

@[expose] def st_BN_3_t75 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_3_ok75 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t75 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t76 : FiniteInitTree4 := .split 2 ⟨false, 23, 32⟩ st_BN_3_t74 st_BN_3_t75

private theorem st_BN_3_ok76 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t76 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok74 st_BN_3_ok75

@[expose] def st_BN_3_t77 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_3_t67 st_BN_3_t76

private theorem st_BN_3_ok77 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_3_t77 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok67 st_BN_3_ok76

@[expose] def st_BN_3_t78 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_3_ok78 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t78 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t79 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_3_ok79 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t79 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t80 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty (.split 2 ⟨false, 391, 640⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk))))

private theorem st_BN_3_ok80 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t80 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t81 : FiniteInitTree4 :=
  .leafOk

private theorem st_BN_3_ok81 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_3_t81 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t82 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ .leafEmpty .leafOk))))

private theorem st_BN_3_ok82 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_3_t82 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t83 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ .leafOk (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 161, 256⟩ .leafOk .leafOk))))

private theorem st_BN_3_ok83 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_3_t83 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t84 : FiniteInitTree4 := .split 2 ⟨false, 391, 640⟩ st_BN_3_t82 st_BN_3_t83

private theorem st_BN_3_ok84 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_3_t84 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok82 st_BN_3_ok83

@[expose] def st_BN_3_t85 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 8000000⟩ st_BN_3_t81 st_BN_3_t84

private theorem st_BN_3_ok85 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_3_t85 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok81 st_BN_3_ok84

@[expose] def st_BN_3_t86 : FiniteInitTree4 :=
  .leafOk

private theorem st_BN_3_ok86 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t86 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t87 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))

private theorem st_BN_3_ok87 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t87 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t88 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 161, 256⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))

private theorem st_BN_3_ok88 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t88 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t89 : FiniteInitTree4 := .split 2 ⟨false, 391, 640⟩ st_BN_3_t87 st_BN_3_t88

private theorem st_BN_3_ok89 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t89 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok87 st_BN_3_ok88

@[expose] def st_BN_3_t90 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 8000000⟩ st_BN_3_t86 st_BN_3_t89

private theorem st_BN_3_ok90 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t90 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok86 st_BN_3_ok89

@[expose] def st_BN_3_t91 : FiniteInitTree4 := .split 3 ⟨false, 1902173, 4000000⟩ st_BN_3_t85 st_BN_3_t90

private theorem st_BN_3_ok91 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t91 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok85 st_BN_3_ok90

@[expose] def st_BN_3_t92 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ st_BN_3_t80 st_BN_3_t91

private theorem st_BN_3_ok92 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t92 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok80 st_BN_3_ok91

@[expose] def st_BN_3_t93 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1902173, 4000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty (.split 2 ⟨false, 437, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 767391, 1600000⟩ .leafOk (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty))) .leafEmpty))))

private theorem st_BN_3_ok93 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t93 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t94 : FiniteInitTree4 := .split 2 ⟨false, 207, 320⟩ st_BN_3_t92 st_BN_3_t93

private theorem st_BN_3_ok94 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t94 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok92 st_BN_3_ok93

@[expose] def st_BN_3_t95 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_3_t79 st_BN_3_t94

private theorem st_BN_3_ok95 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_3_t95 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok79 st_BN_3_ok94

@[expose] def st_BN_3_t96 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨false, 207, 320⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem st_BN_3_ok96 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t96 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t97 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_3_t95 st_BN_3_t96

private theorem st_BN_3_ok97 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t97 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok95 st_BN_3_ok96

@[expose] def st_BN_3_t98 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_3_ok98 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t98 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t99 : FiniteInitTree4 := .split 2 ⟨false, 23, 32⟩ st_BN_3_t97 st_BN_3_t98

private theorem st_BN_3_ok99 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t99 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok97 st_BN_3_ok98

@[expose] def st_BN_3_t100 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_3_t78 st_BN_3_t99

private theorem st_BN_3_ok100 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_3_t100 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok78 st_BN_3_ok99

@[expose] def st_BN_3_t101 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_3_t77 st_BN_3_t100

private theorem st_BN_3_ok101 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t101 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok77 st_BN_3_ok100

@[expose] def st_BN_3_t102 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_3_ok102 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 80⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t102 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_3_t103 : FiniteInitTree4 := .split 2 ⟨false, 69, 80⟩ st_BN_3_t101 st_BN_3_t102

private theorem st_BN_3_ok103 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t103 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 80⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok101 st_BN_3_ok102

@[expose] def st_BN_3_t104 : FiniteInitTree4 := .split 2 ⟨false, 23, 40⟩ st_BN_3_t66 st_BN_3_t103

private theorem st_BN_3_ok104 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t104 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok66 st_BN_3_ok103

@[expose] def st_BN_3_t105 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_BN_3_t13 st_BN_3_t104

private theorem st_BN_3_ok105 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t105 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok13 st_BN_3_ok104

@[expose] def st_BN_3_t106 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ st_BN_3_t12 st_BN_3_t105

private theorem st_BN_3_ok106 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1417254515804379562⟩, ⟨false, 1417254515804379563⟩⟩) (some ⟨false, 1675718326439979981⟩) hcS_BN ⟨false, 1373181531805042609⟩ ⟨false, 1631735374080937776⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_3_t106 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_3_ok12 st_BN_3_ok105

@[expose] def st_BN_3 : FiniteInitStageSpec :=
  { rawIn := (some ⟨61463617, 50000000⟩), dIn := (some ⟨36336349, 25000000⟩), rawTarget := ⟨465252, 390625⟩, dTarget := ⟨141530483, 100000000⟩, tree := st_BN_3_t106 }

private theorem st_BN_3_ok :
    checkInitStage15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN hcS_BN root_BN (some ⟨61463617, 50000000⟩) (some ⟨36336349, 25000000⟩) st_BN_3 = some ((some ⟨465252, 390625⟩), (some ⟨141530483, 100000000⟩)) :=
  checkInitStage15To19_of_tree (by prawitz_kernel_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) st_BN_3_ok106 (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)

@[expose] def st_BN_4_t0 : FiniteInitTree4 :=
  (.split 2 ⟨true, 69, 80⟩ .leafEmpty (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 32⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 32⟩ .leafEmpty .leafOk) .leafEmpty)))

private theorem st_BN_4_ok0 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t0 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t1 : FiniteInitTree4 :=
  (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 69, 160⟩ .leafOk .leafOk) (.split 2 ⟨true, 69, 160⟩ .leafEmpty .leafOk)) (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 69, 160⟩ .leafOk .leafOk) (.split 2 ⟨true, 69, 160⟩ .leafOk .leafOk)))

private theorem st_BN_4_ok1 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t1 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t2 : FiniteInitTree4 :=
  (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafOk .leafEmpty) (.split 2 ⟨true, 23, 160⟩ .leafOk .leafOk)) (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafOk .leafEmpty) (.split 2 ⟨true, 23, 160⟩ .leafOk .leafOk)))

private theorem st_BN_4_ok2 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t2 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t3 : FiniteInitTree4 := .split 2 ⟨true, 23, 80⟩ st_BN_4_t1 st_BN_4_t2

private theorem st_BN_4_ok3 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t3 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok1 st_BN_4_ok2

@[expose] def st_BN_4_t4 : FiniteInitTree4 := .split 2 ⟨true, 23, 40⟩ st_BN_4_t0 st_BN_4_t3

private theorem st_BN_4_ok4 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t4 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok0 st_BN_4_ok3

@[expose] def st_BN_4_t5 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_4_ok5 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t5 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t6 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_4_ok6 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t6 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t7 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafEmpty (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty))) .leafEmpty)

private theorem st_BN_4_ok7 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t7 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t8 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ (.split 3 ⟨false, 967391, 2000000⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty))) .leafEmpty)

private theorem st_BN_4_ok8 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t8 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t9 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_4_t7 st_BN_4_t8

private theorem st_BN_4_ok9 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t9 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok7 st_BN_4_ok8

@[expose] def st_BN_4_t10 : FiniteInitTree4 := .split 2 ⟨true, 23, 80⟩ st_BN_4_t6 st_BN_4_t9

private theorem st_BN_4_ok10 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t10 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok6 st_BN_4_ok9

@[expose] def st_BN_4_t11 : FiniteInitTree4 := .split 2 ⟨true, 23, 40⟩ st_BN_4_t5 st_BN_4_t10

private theorem st_BN_4_ok11 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t11 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok5 st_BN_4_ok10

@[expose] def st_BN_4_t12 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_BN_4_t4 st_BN_4_t11

private theorem st_BN_4_ok12 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t12 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok4 st_BN_4_ok11

@[expose] def st_BN_4_t13 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 40⟩ (.split 2 ⟨false, 23, 80⟩ (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafOk)) .leafEmpty) .leafEmpty)

private theorem st_BN_4_ok13 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t13 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t14 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 2 ⟨false, 23, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 23, 160⟩ .leafEmpty (.split 3 ⟨false, 902173, 2000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty))))

private theorem st_BN_4_ok14 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t14 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t15 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 160⟩ .leafOk .leafOk)

private theorem st_BN_4_ok15 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t15 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t16 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_4_ok16 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t16 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t17 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1902173, 4000000⟩ .leafOk (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty)

private theorem st_BN_4_ok17 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t17 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t18 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)

private theorem st_BN_4_ok18 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t18 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t19 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_4_t17 st_BN_4_t18

private theorem st_BN_4_ok19 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t19 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok17 st_BN_4_ok18

@[expose] def st_BN_4_t20 : FiniteInitTree4 := .split 2 ⟨false, 23, 160⟩ st_BN_4_t16 st_BN_4_t19

private theorem st_BN_4_ok20 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t20 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok16 st_BN_4_ok19

@[expose] def st_BN_4_t21 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_4_t15 st_BN_4_t20

private theorem st_BN_4_ok21 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t21 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok15 st_BN_4_ok20

@[expose] def st_BN_4_t22 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_4_t14 st_BN_4_t21

private theorem st_BN_4_ok22 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t22 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok14 st_BN_4_ok21

@[expose] def st_BN_4_t23 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 160⟩ .leafOk .leafEmpty)

private theorem st_BN_4_ok23 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t23 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t24 : FiniteInitTree4 :=
  (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) .leafEmpty))

private theorem st_BN_4_ok24 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t24 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t25 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 161, 320⟩ .leafOk .leafEmpty) .leafEmpty)

private theorem st_BN_4_ok25 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } st_BN_4_t25 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t26 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 320⟩ .leafOk .leafOk)

private theorem st_BN_4_ok26 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t26 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t27 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafEmpty .leafOk) .leafEmpty)))

private theorem st_BN_4_ok27 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t27 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t28 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk) (.split 2 ⟨false, 69, 128⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))))))

private theorem st_BN_4_ok28 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t28 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t29 : FiniteInitTree4 := .split 2 ⟨false, 161, 320⟩ st_BN_4_t27 st_BN_4_t28

private theorem st_BN_4_ok29 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t29 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok27 st_BN_4_ok28

@[expose] def st_BN_4_t30 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_4_t26 st_BN_4_t29

private theorem st_BN_4_ok30 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t30 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok26 st_BN_4_ok29

@[expose] def st_BN_4_t31 : FiniteInitTree4 := .split 3 ⟨false, 902173, 2000000⟩ st_BN_4_t25 st_BN_4_t30

private theorem st_BN_4_ok31 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t31 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok25 st_BN_4_ok30

@[expose] def st_BN_4_t32 : FiniteInitTree4 := .split 2 ⟨false, 69, 160⟩ st_BN_4_t24 st_BN_4_t31

private theorem st_BN_4_ok32 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t32 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok24 st_BN_4_ok31

@[expose] def st_BN_4_t33 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_4_t23 st_BN_4_t32

private theorem st_BN_4_ok33 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t33 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok23 st_BN_4_ok32

@[expose] def st_BN_4_t34 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 160⟩ .leafOk .leafOk)

private theorem st_BN_4_ok34 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t34 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t35 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 1902173, 4000000⟩ .leafOk (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))

private theorem st_BN_4_ok35 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t35 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t36 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1902173, 4000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 253, 640⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk)) .leafEmpty))))

private theorem st_BN_4_ok36 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t36 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t37 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_4_t35 st_BN_4_t36

private theorem st_BN_4_ok37 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t37 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok35 st_BN_4_ok36

@[expose] def st_BN_4_t38 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))

private theorem st_BN_4_ok38 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t38 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t39 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)))

private theorem st_BN_4_ok39 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t39 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t40 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_4_t38 st_BN_4_t39

private theorem st_BN_4_ok40 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t40 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok38 st_BN_4_ok39

@[expose] def st_BN_4_t41 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_4_t37 st_BN_4_t40

private theorem st_BN_4_ok41 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t41 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok37 st_BN_4_ok40

@[expose] def st_BN_4_t42 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 320⟩ .leafOk .leafOk)

private theorem st_BN_4_ok42 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t42 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t43 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty))

private theorem st_BN_4_ok43 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t43 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t44 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafOk) .leafEmpty))

private theorem st_BN_4_ok44 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t44 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t45 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ st_BN_4_t43 st_BN_4_t44

private theorem st_BN_4_ok45 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t45 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok43 st_BN_4_ok44

@[expose] def st_BN_4_t46 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 69, 128⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty))))))

private theorem st_BN_4_ok46 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t46 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t47 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk) (.split 2 ⟨false, 69, 128⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))))

private theorem st_BN_4_ok47 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_4_t47 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t48 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk)

private theorem st_BN_4_ok48 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t48 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t49 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty)))

private theorem st_BN_4_ok49 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t49 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t50 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))

private theorem st_BN_4_ok50 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t50 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t51 : FiniteInitTree4 := .split 2 ⟨false, 69, 128⟩ st_BN_4_t49 st_BN_4_t50

private theorem st_BN_4_ok51 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t51 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok49 st_BN_4_ok50

@[expose] def st_BN_4_t52 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 8000000⟩ st_BN_4_t48 st_BN_4_t51

private theorem st_BN_4_ok52 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t52 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok48 st_BN_4_ok51

@[expose] def st_BN_4_t53 : FiniteInitTree4 := .split 3 ⟨false, 1902173, 4000000⟩ st_BN_4_t47 st_BN_4_t52

private theorem st_BN_4_ok53 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t53 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok47 st_BN_4_ok52

@[expose] def st_BN_4_t54 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ st_BN_4_t46 st_BN_4_t53

private theorem st_BN_4_ok54 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t54 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok46 st_BN_4_ok53

@[expose] def st_BN_4_t55 : FiniteInitTree4 := .split 2 ⟨false, 161, 320⟩ st_BN_4_t45 st_BN_4_t54

private theorem st_BN_4_ok55 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t55 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok45 st_BN_4_ok54

@[expose] def st_BN_4_t56 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_4_t42 st_BN_4_t55

private theorem st_BN_4_ok56 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t56 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok42 st_BN_4_ok55

@[expose] def st_BN_4_t57 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 320⟩ .leafOk .leafOk)

private theorem st_BN_4_ok57 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t57 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t58 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafOk) .leafEmpty) .leafEmpty))

private theorem st_BN_4_ok58 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t58 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t59 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty))

private theorem st_BN_4_ok59 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t59 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t60 : FiniteInitTree4 := .split 2 ⟨false, 161, 320⟩ st_BN_4_t58 st_BN_4_t59

private theorem st_BN_4_ok60 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t60 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok58 st_BN_4_ok59

@[expose] def st_BN_4_t61 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_4_t57 st_BN_4_t60

private theorem st_BN_4_ok61 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t61 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok57 st_BN_4_ok60

@[expose] def st_BN_4_t62 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_4_t56 st_BN_4_t61

private theorem st_BN_4_ok62 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t62 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok56 st_BN_4_ok61

@[expose] def st_BN_4_t63 : FiniteInitTree4 := .split 2 ⟨false, 69, 160⟩ st_BN_4_t41 st_BN_4_t62

private theorem st_BN_4_ok63 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t63 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok41 st_BN_4_ok62

@[expose] def st_BN_4_t64 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_4_t34 st_BN_4_t63

private theorem st_BN_4_ok64 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t64 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok34 st_BN_4_ok63

@[expose] def st_BN_4_t65 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_4_t33 st_BN_4_t64

private theorem st_BN_4_ok65 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t65 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok33 st_BN_4_ok64

@[expose] def st_BN_4_t66 : FiniteInitTree4 := .split 2 ⟨false, 23, 80⟩ st_BN_4_t22 st_BN_4_t65

private theorem st_BN_4_ok66 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t66 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok22 st_BN_4_ok65

@[expose] def st_BN_4_t67 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_4_ok67 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t67 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t68 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty .leafEmpty)

private theorem st_BN_4_ok68 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } st_BN_4_t68 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t69 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_4_ok69 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t69 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t70 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 391, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty)))))))

private theorem st_BN_4_ok70 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t70 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t71 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_4_ok71 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t71 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t72 : FiniteInitTree4 := .split 2 ⟨false, 207, 320⟩ st_BN_4_t70 st_BN_4_t71

private theorem st_BN_4_ok72 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t72 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok70 st_BN_4_ok71

@[expose] def st_BN_4_t73 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_4_t69 st_BN_4_t72

private theorem st_BN_4_ok73 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t73 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok69 st_BN_4_ok72

@[expose] def st_BN_4_t74 : FiniteInitTree4 := .split 3 ⟨false, 902173, 2000000⟩ st_BN_4_t68 st_BN_4_t73

private theorem st_BN_4_ok74 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t74 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok68 st_BN_4_ok73

@[expose] def st_BN_4_t75 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_4_ok75 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t75 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t76 : FiniteInitTree4 := .split 2 ⟨false, 23, 32⟩ st_BN_4_t74 st_BN_4_t75

private theorem st_BN_4_ok76 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t76 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok74 st_BN_4_ok75

@[expose] def st_BN_4_t77 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_4_t67 st_BN_4_t76

private theorem st_BN_4_ok77 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_4_t77 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok67 st_BN_4_ok76

@[expose] def st_BN_4_t78 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_4_ok78 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t78 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t79 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_4_ok79 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t79 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t80 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty (.split 2 ⟨false, 391, 640⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk))))

private theorem st_BN_4_ok80 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t80 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t81 : FiniteInitTree4 :=
  .leafOk

private theorem st_BN_4_ok81 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_4_t81 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t82 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ .leafEmpty .leafOk))))

private theorem st_BN_4_ok82 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_4_t82 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t83 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ .leafOk (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafOk)))

private theorem st_BN_4_ok83 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_4_t83 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t84 : FiniteInitTree4 := .split 2 ⟨false, 391, 640⟩ st_BN_4_t82 st_BN_4_t83

private theorem st_BN_4_ok84 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_4_t84 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok82 st_BN_4_ok83

@[expose] def st_BN_4_t85 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 8000000⟩ st_BN_4_t81 st_BN_4_t84

private theorem st_BN_4_ok85 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_4_t85 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok81 st_BN_4_ok84

@[expose] def st_BN_4_t86 : FiniteInitTree4 :=
  .leafOk

private theorem st_BN_4_ok86 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t86 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t87 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))

private theorem st_BN_4_ok87 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t87 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t88 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ .leafOk (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 161, 256⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))

private theorem st_BN_4_ok88 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t88 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t89 : FiniteInitTree4 := .split 2 ⟨false, 391, 640⟩ st_BN_4_t87 st_BN_4_t88

private theorem st_BN_4_ok89 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t89 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok87 st_BN_4_ok88

@[expose] def st_BN_4_t90 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 8000000⟩ st_BN_4_t86 st_BN_4_t89

private theorem st_BN_4_ok90 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t90 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok86 st_BN_4_ok89

@[expose] def st_BN_4_t91 : FiniteInitTree4 := .split 3 ⟨false, 1902173, 4000000⟩ st_BN_4_t85 st_BN_4_t90

private theorem st_BN_4_ok91 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t91 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok85 st_BN_4_ok90

@[expose] def st_BN_4_t92 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ st_BN_4_t80 st_BN_4_t91

private theorem st_BN_4_ok92 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t92 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok80 st_BN_4_ok91

@[expose] def st_BN_4_t93 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1902173, 4000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty (.split 2 ⟨false, 437, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 767391, 1600000⟩ .leafOk .leafOk)) .leafEmpty))))

private theorem st_BN_4_ok93 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t93 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t94 : FiniteInitTree4 := .split 2 ⟨false, 207, 320⟩ st_BN_4_t92 st_BN_4_t93

private theorem st_BN_4_ok94 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t94 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok92 st_BN_4_ok93

@[expose] def st_BN_4_t95 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_4_t79 st_BN_4_t94

private theorem st_BN_4_ok95 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_4_t95 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok79 st_BN_4_ok94

@[expose] def st_BN_4_t96 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨false, 207, 320⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem st_BN_4_ok96 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t96 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t97 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_4_t95 st_BN_4_t96

private theorem st_BN_4_ok97 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t97 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok95 st_BN_4_ok96

@[expose] def st_BN_4_t98 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_4_ok98 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t98 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t99 : FiniteInitTree4 := .split 2 ⟨false, 23, 32⟩ st_BN_4_t97 st_BN_4_t98

private theorem st_BN_4_ok99 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t99 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok97 st_BN_4_ok98

@[expose] def st_BN_4_t100 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_4_t78 st_BN_4_t99

private theorem st_BN_4_ok100 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_4_t100 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok78 st_BN_4_ok99

@[expose] def st_BN_4_t101 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_4_t77 st_BN_4_t100

private theorem st_BN_4_ok101 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t101 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok77 st_BN_4_ok100

@[expose] def st_BN_4_t102 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_4_ok102 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 80⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t102 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_4_t103 : FiniteInitTree4 := .split 2 ⟨false, 69, 80⟩ st_BN_4_t101 st_BN_4_t102

private theorem st_BN_4_ok103 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t103 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 80⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok101 st_BN_4_ok102

@[expose] def st_BN_4_t104 : FiniteInitTree4 := .split 2 ⟨false, 23, 40⟩ st_BN_4_t66 st_BN_4_t103

private theorem st_BN_4_ok104 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t104 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok66 st_BN_4_ok103

@[expose] def st_BN_4_t105 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_BN_4_t13 st_BN_4_t104

private theorem st_BN_4_ok105 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t105 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok13 st_BN_4_ok104

@[expose] def st_BN_4_t106 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ st_BN_4_t12 st_BN_4_t105

private theorem st_BN_4_ok106 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1373181531805042609⟩, ⟨false, 1373181531805042610⟩⟩) (some ⟨false, 1631735374080937777⟩) hcS_BN ⟨false, 1370454226810604836⟩ ⟨false, 1628565912160268231⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_4_t106 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_4_ok12 st_BN_4_ok105

@[expose] def st_BN_4 : FiniteInitStageSpec :=
  { rawIn := (some ⟨465252, 390625⟩), dIn := (some ⟨141530483, 100000000⟩), rawTarget := ⟨29716989, 25000000⟩, dTarget := ⟨17656947, 12500000⟩, tree := st_BN_4_t106 }

private theorem st_BN_4_ok :
    checkInitStage15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN hcS_BN root_BN (some ⟨465252, 390625⟩) (some ⟨141530483, 100000000⟩) st_BN_4 = some ((some ⟨29716989, 25000000⟩), (some ⟨17656947, 12500000⟩)) :=
  checkInitStage15To19_of_tree (by prawitz_kernel_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) st_BN_4_ok106 (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)

@[expose] def st_BN_5_t0 : FiniteInitTree4 :=
  (.split 2 ⟨true, 69, 80⟩ .leafEmpty (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 32⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 32⟩ .leafEmpty .leafOk) .leafEmpty)))

private theorem st_BN_5_ok0 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t0 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t1 : FiniteInitTree4 :=
  (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 69, 160⟩ .leafOk .leafOk) (.split 2 ⟨true, 69, 160⟩ .leafEmpty .leafOk)) (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 69, 160⟩ .leafOk .leafOk) (.split 2 ⟨true, 69, 160⟩ .leafOk .leafOk)))

private theorem st_BN_5_ok1 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t1 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t2 : FiniteInitTree4 :=
  (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafOk .leafEmpty) (.split 2 ⟨true, 23, 160⟩ .leafOk .leafOk)) (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafOk .leafEmpty) (.split 2 ⟨true, 23, 160⟩ .leafOk .leafOk)))

private theorem st_BN_5_ok2 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t2 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t3 : FiniteInitTree4 := .split 2 ⟨true, 23, 80⟩ st_BN_5_t1 st_BN_5_t2

private theorem st_BN_5_ok3 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t3 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok1 st_BN_5_ok2

@[expose] def st_BN_5_t4 : FiniteInitTree4 := .split 2 ⟨true, 23, 40⟩ st_BN_5_t0 st_BN_5_t3

private theorem st_BN_5_ok4 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t4 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok0 st_BN_5_ok3

@[expose] def st_BN_5_t5 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_5_ok5 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t5 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t6 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_5_ok6 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t6 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t7 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafEmpty (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty))) .leafEmpty)

private theorem st_BN_5_ok7 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t7 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t8 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ (.split 3 ⟨false, 967391, 2000000⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty))) .leafEmpty)

private theorem st_BN_5_ok8 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t8 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t9 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_5_t7 st_BN_5_t8

private theorem st_BN_5_ok9 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t9 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok7 st_BN_5_ok8

@[expose] def st_BN_5_t10 : FiniteInitTree4 := .split 2 ⟨true, 23, 80⟩ st_BN_5_t6 st_BN_5_t9

private theorem st_BN_5_ok10 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t10 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok6 st_BN_5_ok9

@[expose] def st_BN_5_t11 : FiniteInitTree4 := .split 2 ⟨true, 23, 40⟩ st_BN_5_t5 st_BN_5_t10

private theorem st_BN_5_ok11 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t11 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok5 st_BN_5_ok10

@[expose] def st_BN_5_t12 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_BN_5_t4 st_BN_5_t11

private theorem st_BN_5_ok12 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t12 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok4 st_BN_5_ok11

@[expose] def st_BN_5_t13 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 40⟩ (.split 2 ⟨false, 23, 80⟩ (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafOk)) .leafEmpty) .leafEmpty)

private theorem st_BN_5_ok13 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t13 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t14 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 2 ⟨false, 23, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 23, 160⟩ .leafEmpty (.split 3 ⟨false, 902173, 2000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty))))

private theorem st_BN_5_ok14 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t14 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t15 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 160⟩ .leafOk .leafOk)

private theorem st_BN_5_ok15 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t15 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t16 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_5_ok16 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t16 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t17 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1902173, 4000000⟩ .leafOk (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty)

private theorem st_BN_5_ok17 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t17 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t18 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)

private theorem st_BN_5_ok18 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t18 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t19 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_5_t17 st_BN_5_t18

private theorem st_BN_5_ok19 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t19 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok17 st_BN_5_ok18

@[expose] def st_BN_5_t20 : FiniteInitTree4 := .split 2 ⟨false, 23, 160⟩ st_BN_5_t16 st_BN_5_t19

private theorem st_BN_5_ok20 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t20 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok16 st_BN_5_ok19

@[expose] def st_BN_5_t21 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_5_t15 st_BN_5_t20

private theorem st_BN_5_ok21 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t21 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok15 st_BN_5_ok20

@[expose] def st_BN_5_t22 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_5_t14 st_BN_5_t21

private theorem st_BN_5_ok22 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t22 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok14 st_BN_5_ok21

@[expose] def st_BN_5_t23 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 160⟩ .leafOk .leafEmpty)

private theorem st_BN_5_ok23 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t23 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t24 : FiniteInitTree4 :=
  (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) .leafEmpty))

private theorem st_BN_5_ok24 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t24 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t25 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 161, 320⟩ .leafOk .leafEmpty) .leafEmpty)

private theorem st_BN_5_ok25 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } st_BN_5_t25 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t26 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 320⟩ .leafOk .leafOk)

private theorem st_BN_5_ok26 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t26 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t27 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafEmpty .leafOk) .leafEmpty)))

private theorem st_BN_5_ok27 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t27 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t28 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk) (.split 2 ⟨false, 69, 128⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))))))

private theorem st_BN_5_ok28 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t28 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t29 : FiniteInitTree4 := .split 2 ⟨false, 161, 320⟩ st_BN_5_t27 st_BN_5_t28

private theorem st_BN_5_ok29 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t29 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok27 st_BN_5_ok28

@[expose] def st_BN_5_t30 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_5_t26 st_BN_5_t29

private theorem st_BN_5_ok30 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t30 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok26 st_BN_5_ok29

@[expose] def st_BN_5_t31 : FiniteInitTree4 := .split 3 ⟨false, 902173, 2000000⟩ st_BN_5_t25 st_BN_5_t30

private theorem st_BN_5_ok31 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t31 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok25 st_BN_5_ok30

@[expose] def st_BN_5_t32 : FiniteInitTree4 := .split 2 ⟨false, 69, 160⟩ st_BN_5_t24 st_BN_5_t31

private theorem st_BN_5_ok32 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t32 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok24 st_BN_5_ok31

@[expose] def st_BN_5_t33 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_5_t23 st_BN_5_t32

private theorem st_BN_5_ok33 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t33 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok23 st_BN_5_ok32

@[expose] def st_BN_5_t34 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 160⟩ .leafOk .leafOk)

private theorem st_BN_5_ok34 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t34 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t35 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 1902173, 4000000⟩ .leafOk (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))

private theorem st_BN_5_ok35 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t35 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t36 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1902173, 4000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 253, 640⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk)) .leafEmpty))))

private theorem st_BN_5_ok36 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t36 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t37 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_5_t35 st_BN_5_t36

private theorem st_BN_5_ok37 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t37 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok35 st_BN_5_ok36

@[expose] def st_BN_5_t38 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))

private theorem st_BN_5_ok38 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t38 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t39 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)))

private theorem st_BN_5_ok39 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t39 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t40 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_5_t38 st_BN_5_t39

private theorem st_BN_5_ok40 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t40 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok38 st_BN_5_ok39

@[expose] def st_BN_5_t41 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_5_t37 st_BN_5_t40

private theorem st_BN_5_ok41 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t41 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok37 st_BN_5_ok40

@[expose] def st_BN_5_t42 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 320⟩ .leafOk .leafOk)

private theorem st_BN_5_ok42 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t42 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t43 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty))

private theorem st_BN_5_ok43 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t43 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t44 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafOk) .leafEmpty))

private theorem st_BN_5_ok44 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t44 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t45 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ st_BN_5_t43 st_BN_5_t44

private theorem st_BN_5_ok45 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t45 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok43 st_BN_5_ok44

@[expose] def st_BN_5_t46 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 69, 128⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty))))))

private theorem st_BN_5_ok46 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t46 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t47 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk) (.split 2 ⟨false, 69, 128⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))))

private theorem st_BN_5_ok47 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_5_t47 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t48 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk)

private theorem st_BN_5_ok48 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t48 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t49 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty)))

private theorem st_BN_5_ok49 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t49 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t50 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))

private theorem st_BN_5_ok50 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t50 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t51 : FiniteInitTree4 := .split 2 ⟨false, 69, 128⟩ st_BN_5_t49 st_BN_5_t50

private theorem st_BN_5_ok51 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t51 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok49 st_BN_5_ok50

@[expose] def st_BN_5_t52 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 8000000⟩ st_BN_5_t48 st_BN_5_t51

private theorem st_BN_5_ok52 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t52 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok48 st_BN_5_ok51

@[expose] def st_BN_5_t53 : FiniteInitTree4 := .split 3 ⟨false, 1902173, 4000000⟩ st_BN_5_t47 st_BN_5_t52

private theorem st_BN_5_ok53 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t53 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok47 st_BN_5_ok52

@[expose] def st_BN_5_t54 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ st_BN_5_t46 st_BN_5_t53

private theorem st_BN_5_ok54 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t54 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok46 st_BN_5_ok53

@[expose] def st_BN_5_t55 : FiniteInitTree4 := .split 2 ⟨false, 161, 320⟩ st_BN_5_t45 st_BN_5_t54

private theorem st_BN_5_ok55 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t55 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok45 st_BN_5_ok54

@[expose] def st_BN_5_t56 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_5_t42 st_BN_5_t55

private theorem st_BN_5_ok56 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t56 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok42 st_BN_5_ok55

@[expose] def st_BN_5_t57 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 320⟩ .leafOk .leafOk)

private theorem st_BN_5_ok57 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t57 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t58 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafOk) .leafEmpty) .leafEmpty))

private theorem st_BN_5_ok58 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t58 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t59 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty))

private theorem st_BN_5_ok59 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t59 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t60 : FiniteInitTree4 := .split 2 ⟨false, 161, 320⟩ st_BN_5_t58 st_BN_5_t59

private theorem st_BN_5_ok60 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t60 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok58 st_BN_5_ok59

@[expose] def st_BN_5_t61 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_5_t57 st_BN_5_t60

private theorem st_BN_5_ok61 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t61 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok57 st_BN_5_ok60

@[expose] def st_BN_5_t62 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_5_t56 st_BN_5_t61

private theorem st_BN_5_ok62 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t62 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok56 st_BN_5_ok61

@[expose] def st_BN_5_t63 : FiniteInitTree4 := .split 2 ⟨false, 69, 160⟩ st_BN_5_t41 st_BN_5_t62

private theorem st_BN_5_ok63 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t63 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok41 st_BN_5_ok62

@[expose] def st_BN_5_t64 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_5_t34 st_BN_5_t63

private theorem st_BN_5_ok64 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t64 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok34 st_BN_5_ok63

@[expose] def st_BN_5_t65 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_5_t33 st_BN_5_t64

private theorem st_BN_5_ok65 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t65 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok33 st_BN_5_ok64

@[expose] def st_BN_5_t66 : FiniteInitTree4 := .split 2 ⟨false, 23, 80⟩ st_BN_5_t22 st_BN_5_t65

private theorem st_BN_5_ok66 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t66 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok22 st_BN_5_ok65

@[expose] def st_BN_5_t67 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_5_ok67 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t67 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t68 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty .leafEmpty)

private theorem st_BN_5_ok68 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } st_BN_5_t68 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t69 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_5_ok69 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t69 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t70 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 391, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty)))))))

private theorem st_BN_5_ok70 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t70 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t71 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_5_ok71 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t71 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t72 : FiniteInitTree4 := .split 2 ⟨false, 207, 320⟩ st_BN_5_t70 st_BN_5_t71

private theorem st_BN_5_ok72 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t72 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok70 st_BN_5_ok71

@[expose] def st_BN_5_t73 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_5_t69 st_BN_5_t72

private theorem st_BN_5_ok73 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t73 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok69 st_BN_5_ok72

@[expose] def st_BN_5_t74 : FiniteInitTree4 := .split 3 ⟨false, 902173, 2000000⟩ st_BN_5_t68 st_BN_5_t73

private theorem st_BN_5_ok74 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t74 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok68 st_BN_5_ok73

@[expose] def st_BN_5_t75 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_5_ok75 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t75 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t76 : FiniteInitTree4 := .split 2 ⟨false, 23, 32⟩ st_BN_5_t74 st_BN_5_t75

private theorem st_BN_5_ok76 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t76 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok74 st_BN_5_ok75

@[expose] def st_BN_5_t77 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_5_t67 st_BN_5_t76

private theorem st_BN_5_ok77 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_5_t77 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok67 st_BN_5_ok76

@[expose] def st_BN_5_t78 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_5_ok78 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t78 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t79 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_5_ok79 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t79 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t80 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty (.split 2 ⟨false, 391, 640⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk))))

private theorem st_BN_5_ok80 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t80 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t81 : FiniteInitTree4 :=
  .leafOk

private theorem st_BN_5_ok81 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_5_t81 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t82 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ .leafEmpty .leafOk))))

private theorem st_BN_5_ok82 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_5_t82 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t83 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ .leafOk (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafOk)))

private theorem st_BN_5_ok83 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_5_t83 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t84 : FiniteInitTree4 := .split 2 ⟨false, 391, 640⟩ st_BN_5_t82 st_BN_5_t83

private theorem st_BN_5_ok84 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_5_t84 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok82 st_BN_5_ok83

@[expose] def st_BN_5_t85 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 8000000⟩ st_BN_5_t81 st_BN_5_t84

private theorem st_BN_5_ok85 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_5_t85 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok81 st_BN_5_ok84

@[expose] def st_BN_5_t86 : FiniteInitTree4 :=
  .leafOk

private theorem st_BN_5_ok86 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t86 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t87 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))

private theorem st_BN_5_ok87 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t87 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t88 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ .leafOk (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 161, 256⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))

private theorem st_BN_5_ok88 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t88 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t89 : FiniteInitTree4 := .split 2 ⟨false, 391, 640⟩ st_BN_5_t87 st_BN_5_t88

private theorem st_BN_5_ok89 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t89 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok87 st_BN_5_ok88

@[expose] def st_BN_5_t90 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 8000000⟩ st_BN_5_t86 st_BN_5_t89

private theorem st_BN_5_ok90 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t90 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok86 st_BN_5_ok89

@[expose] def st_BN_5_t91 : FiniteInitTree4 := .split 3 ⟨false, 1902173, 4000000⟩ st_BN_5_t85 st_BN_5_t90

private theorem st_BN_5_ok91 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t91 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok85 st_BN_5_ok90

@[expose] def st_BN_5_t92 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ st_BN_5_t80 st_BN_5_t91

private theorem st_BN_5_ok92 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t92 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok80 st_BN_5_ok91

@[expose] def st_BN_5_t93 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1902173, 4000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty (.split 2 ⟨false, 437, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 767391, 1600000⟩ .leafOk .leafOk)) .leafEmpty))))

private theorem st_BN_5_ok93 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t93 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t94 : FiniteInitTree4 := .split 2 ⟨false, 207, 320⟩ st_BN_5_t92 st_BN_5_t93

private theorem st_BN_5_ok94 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t94 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok92 st_BN_5_ok93

@[expose] def st_BN_5_t95 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_5_t79 st_BN_5_t94

private theorem st_BN_5_ok95 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_5_t95 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok79 st_BN_5_ok94

@[expose] def st_BN_5_t96 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨false, 207, 320⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem st_BN_5_ok96 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t96 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t97 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_5_t95 st_BN_5_t96

private theorem st_BN_5_ok97 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t97 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok95 st_BN_5_ok96

@[expose] def st_BN_5_t98 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_5_ok98 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t98 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t99 : FiniteInitTree4 := .split 2 ⟨false, 23, 32⟩ st_BN_5_t97 st_BN_5_t98

private theorem st_BN_5_ok99 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t99 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok97 st_BN_5_ok98

@[expose] def st_BN_5_t100 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_5_t78 st_BN_5_t99

private theorem st_BN_5_ok100 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_5_t100 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok78 st_BN_5_ok99

@[expose] def st_BN_5_t101 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_5_t77 st_BN_5_t100

private theorem st_BN_5_ok101 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t101 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok77 st_BN_5_ok100

@[expose] def st_BN_5_t102 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_5_ok102 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 80⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t102 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_5_t103 : FiniteInitTree4 := .split 2 ⟨false, 69, 80⟩ st_BN_5_t101 st_BN_5_t102

private theorem st_BN_5_ok103 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t103 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 80⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok101 st_BN_5_ok102

@[expose] def st_BN_5_t104 : FiniteInitTree4 := .split 2 ⟨false, 23, 40⟩ st_BN_5_t66 st_BN_5_t103

private theorem st_BN_5_ok104 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t104 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok66 st_BN_5_ok103

@[expose] def st_BN_5_t105 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_BN_5_t13 st_BN_5_t104

private theorem st_BN_5_ok105 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t105 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok13 st_BN_5_ok104

@[expose] def st_BN_5_t106 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ st_BN_5_t12 st_BN_5_t105

private theorem st_BN_5_ok106 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370454226810604836⟩, ⟨false, 1370454226810604837⟩⟩) (some ⟨false, 1628565912160268232⟩) hcS_BN ⟨false, 1370116536101905490⟩ ⟨false, 1628161916935838946⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_5_t106 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_5_ok12 st_BN_5_ok105

@[expose] def st_BN_5 : FiniteInitStageSpec :=
  { rawIn := (some ⟨29716989, 25000000⟩), dIn := (some ⟨17656947, 12500000⟩), rawTarget := ⟨59419333, 50000000⟩, dTarget := ⟨28244107, 20000000⟩, tree := st_BN_5_t106 }

private theorem st_BN_5_ok :
    checkInitStage15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN hcS_BN root_BN (some ⟨29716989, 25000000⟩) (some ⟨17656947, 12500000⟩) st_BN_5 = some ((some ⟨59419333, 50000000⟩), (some ⟨28244107, 20000000⟩)) :=
  checkInitStage15To19_of_tree (by prawitz_kernel_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) st_BN_5_ok106 (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)

@[expose] def st_BN_6_t0 : FiniteInitTree4 :=
  (.split 2 ⟨true, 69, 80⟩ .leafEmpty (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 32⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 32⟩ .leafEmpty .leafOk) .leafEmpty)))

private theorem st_BN_6_ok0 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t0 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t1 : FiniteInitTree4 :=
  (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 69, 160⟩ .leafOk .leafOk) (.split 2 ⟨true, 69, 160⟩ .leafEmpty .leafOk)) (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 69, 160⟩ .leafOk .leafOk) (.split 2 ⟨true, 69, 160⟩ .leafOk .leafOk)))

private theorem st_BN_6_ok1 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t1 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t2 : FiniteInitTree4 :=
  (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafOk .leafEmpty) (.split 2 ⟨true, 23, 160⟩ .leafOk .leafOk)) (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafOk .leafEmpty) (.split 2 ⟨true, 23, 160⟩ .leafOk .leafOk)))

private theorem st_BN_6_ok2 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t2 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t3 : FiniteInitTree4 := .split 2 ⟨true, 23, 80⟩ st_BN_6_t1 st_BN_6_t2

private theorem st_BN_6_ok3 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t3 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok1 st_BN_6_ok2

@[expose] def st_BN_6_t4 : FiniteInitTree4 := .split 2 ⟨true, 23, 40⟩ st_BN_6_t0 st_BN_6_t3

private theorem st_BN_6_ok4 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t4 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok0 st_BN_6_ok3

@[expose] def st_BN_6_t5 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_6_ok5 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t5 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t6 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_6_ok6 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t6 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t7 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafEmpty (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty))) .leafEmpty)

private theorem st_BN_6_ok7 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t7 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t8 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ (.split 3 ⟨false, 967391, 2000000⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty))) .leafEmpty)

private theorem st_BN_6_ok8 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t8 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t9 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_6_t7 st_BN_6_t8

private theorem st_BN_6_ok9 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t9 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok7 st_BN_6_ok8

@[expose] def st_BN_6_t10 : FiniteInitTree4 := .split 2 ⟨true, 23, 80⟩ st_BN_6_t6 st_BN_6_t9

private theorem st_BN_6_ok10 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t10 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok6 st_BN_6_ok9

@[expose] def st_BN_6_t11 : FiniteInitTree4 := .split 2 ⟨true, 23, 40⟩ st_BN_6_t5 st_BN_6_t10

private theorem st_BN_6_ok11 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t11 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok5 st_BN_6_ok10

@[expose] def st_BN_6_t12 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_BN_6_t4 st_BN_6_t11

private theorem st_BN_6_ok12 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t12 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok4 st_BN_6_ok11

@[expose] def st_BN_6_t13 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 40⟩ (.split 2 ⟨false, 23, 80⟩ (.split 3 ⟨false, 467391, 1000000⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafOk)) .leafEmpty) .leafEmpty)

private theorem st_BN_6_ok13 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t13 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t14 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 2 ⟨false, 23, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 23, 160⟩ .leafEmpty (.split 3 ⟨false, 902173, 2000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty))))

private theorem st_BN_6_ok14 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t14 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t15 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 160⟩ .leafOk .leafOk)

private theorem st_BN_6_ok15 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t15 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t16 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_6_ok16 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t16 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t17 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1902173, 4000000⟩ .leafOk (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty)

private theorem st_BN_6_ok17 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t17 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t18 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)

private theorem st_BN_6_ok18 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t18 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t19 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_6_t17 st_BN_6_t18

private theorem st_BN_6_ok19 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t19 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok17 st_BN_6_ok18

@[expose] def st_BN_6_t20 : FiniteInitTree4 := .split 2 ⟨false, 23, 160⟩ st_BN_6_t16 st_BN_6_t19

private theorem st_BN_6_ok20 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t20 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok16 st_BN_6_ok19

@[expose] def st_BN_6_t21 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_6_t15 st_BN_6_t20

private theorem st_BN_6_ok21 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t21 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok15 st_BN_6_ok20

@[expose] def st_BN_6_t22 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_6_t14 st_BN_6_t21

private theorem st_BN_6_ok22 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t22 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok14 st_BN_6_ok21

@[expose] def st_BN_6_t23 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 160⟩ .leafOk .leafEmpty)

private theorem st_BN_6_ok23 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t23 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t24 : FiniteInitTree4 :=
  (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) .leafEmpty))

private theorem st_BN_6_ok24 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t24 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t25 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 161, 320⟩ .leafOk .leafEmpty) .leafEmpty)

private theorem st_BN_6_ok25 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } st_BN_6_t25 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t26 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 320⟩ .leafOk .leafOk)

private theorem st_BN_6_ok26 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t26 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t27 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafEmpty .leafOk) .leafEmpty)))

private theorem st_BN_6_ok27 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t27 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t28 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk) (.split 2 ⟨false, 69, 128⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))))))

private theorem st_BN_6_ok28 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t28 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t29 : FiniteInitTree4 := .split 2 ⟨false, 161, 320⟩ st_BN_6_t27 st_BN_6_t28

private theorem st_BN_6_ok29 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t29 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok27 st_BN_6_ok28

@[expose] def st_BN_6_t30 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_6_t26 st_BN_6_t29

private theorem st_BN_6_ok30 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t30 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok26 st_BN_6_ok29

@[expose] def st_BN_6_t31 : FiniteInitTree4 := .split 3 ⟨false, 902173, 2000000⟩ st_BN_6_t25 st_BN_6_t30

private theorem st_BN_6_ok31 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t31 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok25 st_BN_6_ok30

@[expose] def st_BN_6_t32 : FiniteInitTree4 := .split 2 ⟨false, 69, 160⟩ st_BN_6_t24 st_BN_6_t31

private theorem st_BN_6_ok32 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t32 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok24 st_BN_6_ok31

@[expose] def st_BN_6_t33 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_6_t23 st_BN_6_t32

private theorem st_BN_6_ok33 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t33 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok23 st_BN_6_ok32

@[expose] def st_BN_6_t34 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 160⟩ .leafOk .leafOk)

private theorem st_BN_6_ok34 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t34 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t35 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 1902173, 4000000⟩ .leafOk (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))

private theorem st_BN_6_ok35 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t35 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t36 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1902173, 4000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 253, 640⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk)) .leafEmpty))))

private theorem st_BN_6_ok36 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t36 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t37 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_6_t35 st_BN_6_t36

private theorem st_BN_6_ok37 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t37 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok35 st_BN_6_ok36

@[expose] def st_BN_6_t38 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))

private theorem st_BN_6_ok38 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t38 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t39 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)))

private theorem st_BN_6_ok39 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t39 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t40 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_6_t38 st_BN_6_t39

private theorem st_BN_6_ok40 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t40 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok38 st_BN_6_ok39

@[expose] def st_BN_6_t41 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_6_t37 st_BN_6_t40

private theorem st_BN_6_ok41 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t41 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok37 st_BN_6_ok40

@[expose] def st_BN_6_t42 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 320⟩ .leafOk .leafOk)

private theorem st_BN_6_ok42 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t42 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t43 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty))

private theorem st_BN_6_ok43 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t43 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t44 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafOk) .leafEmpty))

private theorem st_BN_6_ok44 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t44 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t45 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ st_BN_6_t43 st_BN_6_t44

private theorem st_BN_6_ok45 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t45 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok43 st_BN_6_ok44

@[expose] def st_BN_6_t46 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 69, 128⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty))))))

private theorem st_BN_6_ok46 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t46 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t47 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk) (.split 2 ⟨false, 69, 128⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))))

private theorem st_BN_6_ok47 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_6_t47 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t48 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk)

private theorem st_BN_6_ok48 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t48 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t49 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty)))

private theorem st_BN_6_ok49 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t49 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t50 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))

private theorem st_BN_6_ok50 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t50 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t51 : FiniteInitTree4 := .split 2 ⟨false, 69, 128⟩ st_BN_6_t49 st_BN_6_t50

private theorem st_BN_6_ok51 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t51 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok49 st_BN_6_ok50

@[expose] def st_BN_6_t52 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 8000000⟩ st_BN_6_t48 st_BN_6_t51

private theorem st_BN_6_ok52 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t52 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok48 st_BN_6_ok51

@[expose] def st_BN_6_t53 : FiniteInitTree4 := .split 3 ⟨false, 1902173, 4000000⟩ st_BN_6_t47 st_BN_6_t52

private theorem st_BN_6_ok53 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t53 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok47 st_BN_6_ok52

@[expose] def st_BN_6_t54 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ st_BN_6_t46 st_BN_6_t53

private theorem st_BN_6_ok54 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t54 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok46 st_BN_6_ok53

@[expose] def st_BN_6_t55 : FiniteInitTree4 := .split 2 ⟨false, 161, 320⟩ st_BN_6_t45 st_BN_6_t54

private theorem st_BN_6_ok55 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t55 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok45 st_BN_6_ok54

@[expose] def st_BN_6_t56 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_6_t42 st_BN_6_t55

private theorem st_BN_6_ok56 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t56 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok42 st_BN_6_ok55

@[expose] def st_BN_6_t57 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 320⟩ .leafOk .leafOk)

private theorem st_BN_6_ok57 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t57 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t58 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafOk) .leafEmpty) .leafEmpty))

private theorem st_BN_6_ok58 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t58 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t59 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty))

private theorem st_BN_6_ok59 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t59 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t60 : FiniteInitTree4 := .split 2 ⟨false, 161, 320⟩ st_BN_6_t58 st_BN_6_t59

private theorem st_BN_6_ok60 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t60 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok58 st_BN_6_ok59

@[expose] def st_BN_6_t61 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_6_t57 st_BN_6_t60

private theorem st_BN_6_ok61 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t61 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok57 st_BN_6_ok60

@[expose] def st_BN_6_t62 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_6_t56 st_BN_6_t61

private theorem st_BN_6_ok62 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t62 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok56 st_BN_6_ok61

@[expose] def st_BN_6_t63 : FiniteInitTree4 := .split 2 ⟨false, 69, 160⟩ st_BN_6_t41 st_BN_6_t62

private theorem st_BN_6_ok63 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t63 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok41 st_BN_6_ok62

@[expose] def st_BN_6_t64 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_6_t34 st_BN_6_t63

private theorem st_BN_6_ok64 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t64 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok34 st_BN_6_ok63

@[expose] def st_BN_6_t65 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_6_t33 st_BN_6_t64

private theorem st_BN_6_ok65 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t65 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok33 st_BN_6_ok64

@[expose] def st_BN_6_t66 : FiniteInitTree4 := .split 2 ⟨false, 23, 80⟩ st_BN_6_t22 st_BN_6_t65

private theorem st_BN_6_ok66 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t66 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok22 st_BN_6_ok65

@[expose] def st_BN_6_t67 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_6_ok67 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t67 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t68 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty .leafEmpty)

private theorem st_BN_6_ok68 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } st_BN_6_t68 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t69 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_6_ok69 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t69 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t70 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 391, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty)))))))

private theorem st_BN_6_ok70 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t70 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t71 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_6_ok71 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t71 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t72 : FiniteInitTree4 := .split 2 ⟨false, 207, 320⟩ st_BN_6_t70 st_BN_6_t71

private theorem st_BN_6_ok72 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t72 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok70 st_BN_6_ok71

@[expose] def st_BN_6_t73 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_6_t69 st_BN_6_t72

private theorem st_BN_6_ok73 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t73 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok69 st_BN_6_ok72

@[expose] def st_BN_6_t74 : FiniteInitTree4 := .split 3 ⟨false, 902173, 2000000⟩ st_BN_6_t68 st_BN_6_t73

private theorem st_BN_6_ok74 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t74 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok68 st_BN_6_ok73

@[expose] def st_BN_6_t75 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_6_ok75 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t75 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t76 : FiniteInitTree4 := .split 2 ⟨false, 23, 32⟩ st_BN_6_t74 st_BN_6_t75

private theorem st_BN_6_ok76 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t76 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok74 st_BN_6_ok75

@[expose] def st_BN_6_t77 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_6_t67 st_BN_6_t76

private theorem st_BN_6_ok77 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } st_BN_6_t77 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok67 st_BN_6_ok76

@[expose] def st_BN_6_t78 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_6_ok78 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t78 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t79 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_6_ok79 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t79 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t80 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty (.split 2 ⟨false, 391, 640⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk))))

private theorem st_BN_6_ok80 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t80 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t81 : FiniteInitTree4 :=
  .leafOk

private theorem st_BN_6_ok81 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_6_t81 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t82 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ .leafEmpty .leafOk))))

private theorem st_BN_6_ok82 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_6_t82 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t83 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ .leafOk (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafOk)))

private theorem st_BN_6_ok83 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_6_t83 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t84 : FiniteInitTree4 := .split 2 ⟨false, 391, 640⟩ st_BN_6_t82 st_BN_6_t83

private theorem st_BN_6_ok84 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_6_t84 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok82 st_BN_6_ok83

@[expose] def st_BN_6_t85 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 8000000⟩ st_BN_6_t81 st_BN_6_t84

private theorem st_BN_6_ok85 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } st_BN_6_t85 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok81 st_BN_6_ok84

@[expose] def st_BN_6_t86 : FiniteInitTree4 :=
  .leafOk

private theorem st_BN_6_ok86 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t86 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t87 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))

private theorem st_BN_6_ok87 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t87 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t88 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ .leafOk (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 161, 256⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))

private theorem st_BN_6_ok88 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t88 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t89 : FiniteInitTree4 := .split 2 ⟨false, 391, 640⟩ st_BN_6_t87 st_BN_6_t88

private theorem st_BN_6_ok89 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t89 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok87 st_BN_6_ok88

@[expose] def st_BN_6_t90 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 8000000⟩ st_BN_6_t86 st_BN_6_t89

private theorem st_BN_6_ok90 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t90 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok86 st_BN_6_ok89

@[expose] def st_BN_6_t91 : FiniteInitTree4 := .split 3 ⟨false, 1902173, 4000000⟩ st_BN_6_t85 st_BN_6_t90

private theorem st_BN_6_ok91 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t91 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok85 st_BN_6_ok90

@[expose] def st_BN_6_t92 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ st_BN_6_t80 st_BN_6_t91

private theorem st_BN_6_ok92 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t92 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok80 st_BN_6_ok91

@[expose] def st_BN_6_t93 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1902173, 4000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty (.split 2 ⟨false, 437, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 767391, 1600000⟩ .leafOk .leafOk)) .leafEmpty))))

private theorem st_BN_6_ok93 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t93 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t94 : FiniteInitTree4 := .split 2 ⟨false, 207, 320⟩ st_BN_6_t92 st_BN_6_t93

private theorem st_BN_6_ok94 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t94 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok92 st_BN_6_ok93

@[expose] def st_BN_6_t95 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ st_BN_6_t79 st_BN_6_t94

private theorem st_BN_6_ok95 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } st_BN_6_t95 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok79 st_BN_6_ok94

@[expose] def st_BN_6_t96 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨false, 207, 320⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem st_BN_6_ok96 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t96 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t97 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ st_BN_6_t95 st_BN_6_t96

private theorem st_BN_6_ok97 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t97 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok95 st_BN_6_ok96

@[expose] def st_BN_6_t98 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_6_ok98 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t98 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t99 : FiniteInitTree4 := .split 2 ⟨false, 23, 32⟩ st_BN_6_t97 st_BN_6_t98

private theorem st_BN_6_ok99 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t99 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok97 st_BN_6_ok98

@[expose] def st_BN_6_t100 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ st_BN_6_t78 st_BN_6_t99

private theorem st_BN_6_ok100 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } st_BN_6_t100 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok78 st_BN_6_ok99

@[expose] def st_BN_6_t101 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ st_BN_6_t77 st_BN_6_t100

private theorem st_BN_6_ok101 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t101 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok77 st_BN_6_ok100

@[expose] def st_BN_6_t102 : FiniteInitTree4 :=
  .leafEmpty

private theorem st_BN_6_ok102 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 80⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t102 = true := by
  prawitz_kernel_rfl

@[expose] def st_BN_6_t103 : FiniteInitTree4 := .split 2 ⟨false, 69, 80⟩ st_BN_6_t101 st_BN_6_t102

private theorem st_BN_6_ok103 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t103 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 80⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok101 st_BN_6_ok102

@[expose] def st_BN_6_t104 : FiniteInitTree4 := .split 2 ⟨false, 23, 40⟩ st_BN_6_t66 st_BN_6_t103

private theorem st_BN_6_ok104 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t104 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok66 st_BN_6_ok103

@[expose] def st_BN_6_t105 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ st_BN_6_t13 st_BN_6_t104

private theorem st_BN_6_ok105 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t105 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok13 st_BN_6_ok104

@[expose] def st_BN_6_t106 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ st_BN_6_t12 st_BN_6_t105

private theorem st_BN_6_ok106 :
    checkInitTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370116536101905490⟩, ⟨false, 1370116536101905491⟩⟩) (some ⟨false, 1628161916935838947⟩) hcS_BN ⟨false, 1370073612834288978⟩ ⟨false, 1628110658045744125⟩ { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } st_BN_6_t106 = true :=
  checkInitTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) st_BN_6_ok12 st_BN_6_ok105

@[expose] def st_BN_6 : FiniteInitStageSpec :=
  { rawIn := (some ⟨59419333, 50000000⟩), dIn := (some ⟨28244107, 20000000⟩), rawTarget := ⟨118834943, 100000000⟩, dTarget := ⟨141216089, 100000000⟩, tree := st_BN_6_t106 }

private theorem st_BN_6_ok :
    checkInitStage15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN hcS_BN root_BN (some ⟨59419333, 50000000⟩) (some ⟨28244107, 20000000⟩) st_BN_6 = some ((some ⟨118834943, 100000000⟩), (some ⟨141216089, 100000000⟩)) :=
  checkInitStage15To19_of_tree (by prawitz_kernel_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) st_BN_6_ok106 (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)

@[expose] def initChainBN_stages : List FiniteInitStageSpec := [st_BN_0, st_BN_1, st_BN_2, st_BN_3, st_BN_4, st_BN_5, st_BN_6]

theorem stages_BN_ok :
    checkInitStageList15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN hcS_BN
      root_BN none none initChainBN_stages = some ((some ⟨118834943, 100000000⟩), (some ⟨141216089, 100000000⟩)) :=
  (checkInitStageList15To19_cons st_BN_0_ok (checkInitStageList15To19_cons st_BN_1_ok (checkInitStageList15To19_cons st_BN_2_ok (checkInitStageList15To19_cons st_BN_3_ok (checkInitStageList15To19_cons st_BN_4_ok (checkInitStageList15To19_cons st_BN_5_ok (checkInitStageList15To19_cons st_BN_6_ok checkInitStageList15To19_nil)))))))

end BerryEsseen.Data.Finite12To14.Floor12

end
