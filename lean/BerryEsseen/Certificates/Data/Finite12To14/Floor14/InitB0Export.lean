module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor14.InitB0Defs

public section

namespace BerryEsseen.Data.Finite12To14.Floor14

open BerryEsseen.FiniteAcq

@[expose] def ft_B0_0 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_0 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 10⟩, gu := ⟨true, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_0 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_1 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨true, 77, 160⟩ (.split 1 ⟨true, 759771, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 759771, 4000000⟩ .leafEmpty .leafEmpty)))

private theorem fok_B0_1 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_1 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_2 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨true, 77, 160⟩ .leafEmpty (.split 1 ⟨true, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) .leafOk)) (.split 2 ⟨true, 77, 160⟩ (.split 1 ⟨true, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨true, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) .leafOk)))

private theorem fok_B0_2 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_2 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_3 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ ft_B0_1 ft_B0_2

private theorem fok_B0_3 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_3 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_1 fok_B0_2

@[expose] def ft_B0_4 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_4 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_4 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_5 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ ft_B0_3 ft_B0_4

private theorem fok_B0_5 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_5 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_3 fok_B0_4

@[expose] def ft_B0_6 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨true, 11, 32⟩ (.split 1 ⟨true, 759771, 4000000⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk)) (.split 1 ⟨true, 759771, 4000000⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk))))

private theorem fok_B0_6 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 33, 80⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_6 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_7 : FiniteInitTree4 :=
  (.split 2 ⟨true, 11, 32⟩ (.split 1 ⟨true, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)) (.split 1 ⟨true, 759771, 4000000⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)))

private theorem fok_B0_7 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 33, 80⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } ft_B0_7 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_8 : FiniteInitTree4 :=
  (.split 2 ⟨true, 11, 32⟩ (.split 1 ⟨true, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)) (.split 1 ⟨true, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)))

private theorem fok_B0_8 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 33, 80⟩, gu := ⟨true, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_8 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_9 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ ft_B0_7 ft_B0_8

private theorem fok_B0_9 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 33, 80⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_9 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 33, 80⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 33, 80⟩, gu := ⟨true, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_7 fok_B0_8

@[expose] def ft_B0_10 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ ft_B0_6 ft_B0_9

private theorem fok_B0_10 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 33, 80⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_10 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 33, 80⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 33, 80⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_6 fok_B0_9

@[expose] def ft_B0_11 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨true, 11, 32⟩ .leafEmpty (.split 1 ⟨true, 253257, 4000000⟩ .leafOk .leafEmpty))) (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨true, 11, 32⟩ .leafEmpty (.split 1 ⟨true, 253257, 4000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨true, 11, 32⟩ .leafEmpty (.split 1 ⟨true, 253257, 4000000⟩ .leafOk .leafEmpty))))

private theorem fok_B0_11 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 33, 80⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_11 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_12 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ ft_B0_10 ft_B0_11

private theorem fok_B0_12 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 33, 80⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_12 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 33, 80⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 33, 80⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_10 fok_B0_11

@[expose] def ft_B0_13 : FiniteInitTree4 := .split 2 ⟨true, 33, 80⟩ ft_B0_5 ft_B0_12

private theorem fok_B0_13 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_13 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 33, 80⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_5 fok_B0_12

@[expose] def ft_B0_14 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨true, 33, 160⟩ (.split 1 ⟨true, 759771, 4000000⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk)) .leafEmpty))

private theorem fok_B0_14 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_14 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_15 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨true, 33, 160⟩ (.split 1 ⟨true, 759771, 4000000⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨true, 33, 160⟩ (.split 1 ⟨true, 759771, 4000000⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)) (.split 1 ⟨true, 759771, 4000000⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk))))

private theorem fok_B0_15 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_15 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_16 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ ft_B0_14 ft_B0_15

private theorem fok_B0_16 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_16 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_14 fok_B0_15

@[expose] def ft_B0_17 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨true, 33, 160⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 33, 160⟩ (.split 1 ⟨true, 253257, 4000000⟩ (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk) (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk))))

private theorem fok_B0_17 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_17 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_18 : FiniteInitTree4 :=
  (.split 2 ⟨true, 33, 160⟩ (.split 1 ⟨true, 253257, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)))

private theorem fok_B0_18 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } ft_B0_18 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_19 : FiniteInitTree4 :=
  (.split 2 ⟨true, 33, 160⟩ (.split 1 ⟨true, 253257, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨true, 253257, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) .leafOk))

private theorem fok_B0_19 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_19 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_20 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ ft_B0_18 ft_B0_19

private theorem fok_B0_20 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_20 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_18 fok_B0_19

@[expose] def ft_B0_21 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ ft_B0_17 ft_B0_20

private theorem fok_B0_21 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_21 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_17 fok_B0_20

@[expose] def ft_B0_22 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ ft_B0_16 ft_B0_21

private theorem fok_B0_22 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_22 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_16 fok_B0_21

@[expose] def ft_B0_23 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_23 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_23 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_24 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨true, 11, 160⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk)) (.split 2 ⟨true, 11, 160⟩ (.split 1 ⟨true, 253257, 4000000⟩ (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk) (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk)) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk)))

private theorem fok_B0_24 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_24 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_25 : FiniteInitTree4 :=
  (.split 2 ⟨true, 11, 160⟩ (.split 1 ⟨true, 253257, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)))

private theorem fok_B0_25 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } ft_B0_25 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_26 : FiniteInitTree4 :=
  (.split 2 ⟨true, 11, 160⟩ (.split 1 ⟨true, 253257, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨true, 253257, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) .leafOk))

private theorem fok_B0_26 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_26 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_27 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ ft_B0_25 ft_B0_26

private theorem fok_B0_27 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_27 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_25 fok_B0_26

@[expose] def ft_B0_28 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ ft_B0_24 ft_B0_27

private theorem fok_B0_28 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_28 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_24 fok_B0_27

@[expose] def ft_B0_29 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ ft_B0_23 ft_B0_28

private theorem fok_B0_29 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_29 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_23 fok_B0_28

@[expose] def ft_B0_30 : FiniteInitTree4 := .split 2 ⟨true, 11, 80⟩ ft_B0_22 ft_B0_29

private theorem fok_B0_30 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_30 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_22 fok_B0_29

@[expose] def ft_B0_31 : FiniteInitTree4 := .split 2 ⟨true, 11, 40⟩ ft_B0_13 ft_B0_30

private theorem fok_B0_31 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_31 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_13 fok_B0_30

@[expose] def ft_B0_32 : FiniteInitTree4 := .split 2 ⟨true, 11, 20⟩ ft_B0_0 ft_B0_31

private theorem fok_B0_32 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_32 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 10⟩, gu := ⟨true, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_0 fok_B0_31

@[expose] def ft_B0_33 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_33 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨true, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_33 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_34 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_34 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_34 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_35 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_35 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_35 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_36 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨true, 11, 160⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 2 ⟨true, 11, 160⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk) .leafEmpty)))

private theorem fok_B0_36 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_36 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_37 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨true, 11, 160⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) .leafEmpty)) (.split 2 ⟨true, 11, 160⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) .leafEmpty)))

private theorem fok_B0_37 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_37 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_38 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ ft_B0_36 ft_B0_37

private theorem fok_B0_38 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_38 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_36 fok_B0_37

@[expose] def ft_B0_39 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_39 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_39 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_40 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ ft_B0_38 ft_B0_39

private theorem fok_B0_40 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_40 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_38 fok_B0_39

@[expose] def ft_B0_41 : FiniteInitTree4 := .split 2 ⟨true, 11, 80⟩ ft_B0_35 ft_B0_40

private theorem fok_B0_41 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_41 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 40⟩, gu := ⟨true, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_35 fok_B0_40

@[expose] def ft_B0_42 : FiniteInitTree4 := .split 2 ⟨true, 11, 40⟩ ft_B0_34 ft_B0_41

private theorem fok_B0_42 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_42 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨true, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_34 fok_B0_41

@[expose] def ft_B0_43 : FiniteInitTree4 := .split 2 ⟨true, 11, 20⟩ ft_B0_33 ft_B0_42

private theorem fok_B0_43 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_43 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨true, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_33 fok_B0_42

@[expose] def ft_B0_44 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ ft_B0_32 ft_B0_43

private theorem fok_B0_44 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_44 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_32 fok_B0_43

@[expose] def ft_B0_45 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_45 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_45 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_46 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨false, 11, 160⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk) .leafEmpty) (.split 2 ⟨false, 11, 160⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk) .leafEmpty))

private theorem fok_B0_46 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_46 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_47 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨false, 11, 160⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨false, 11, 160⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk)))

private theorem fok_B0_47 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_47 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_48 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ ft_B0_46 ft_B0_47

private theorem fok_B0_48 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_48 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_46 fok_B0_47

@[expose] def ft_B0_49 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ ft_B0_45 ft_B0_48

private theorem fok_B0_49 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_49 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_45 fok_B0_48

@[expose] def ft_B0_50 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_50 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_50 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_51 : FiniteInitTree4 := .split 2 ⟨false, 11, 80⟩ ft_B0_49 ft_B0_50

private theorem fok_B0_51 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_51 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_49 fok_B0_50

@[expose] def ft_B0_52 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_52 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_52 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_53 : FiniteInitTree4 := .split 2 ⟨false, 11, 40⟩ ft_B0_51 ft_B0_52

private theorem fok_B0_53 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_53 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_51 fok_B0_52

@[expose] def ft_B0_54 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_54 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 11, 20⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_54 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_55 : FiniteInitTree4 := .split 2 ⟨false, 11, 20⟩ ft_B0_53 ft_B0_54

private theorem fok_B0_55 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_55 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 11, 20⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_53 fok_B0_54

@[expose] def ft_B0_56 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨false, 11, 160⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 11, 160⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ .leafOk (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk))))

private theorem fok_B0_56 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_56 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_57 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨false, 11, 160⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ .leafOk (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk))) (.split 2 ⟨false, 11, 160⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafOk (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)) (.split 1 ⟨false, 253257, 4000000⟩ .leafOk (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk))))

private theorem fok_B0_57 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_57 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_58 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ ft_B0_56 ft_B0_57

private theorem fok_B0_58 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_58 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_56 fok_B0_57

@[expose] def ft_B0_59 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_59 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_59 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_60 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ ft_B0_58 ft_B0_59

private theorem fok_B0_60 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_60 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_58 fok_B0_59

@[expose] def ft_B0_61 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨false, 33, 160⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨false, 33, 160⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafOk (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk)) (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafOk)))

private theorem fok_B0_61 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_61 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_62 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨false, 33, 160⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)) (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk))) (.split 2 ⟨false, 33, 160⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafOk)))

private theorem fok_B0_62 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_62 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_63 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ ft_B0_61 ft_B0_62

private theorem fok_B0_63 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_63 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_61 fok_B0_62

@[expose] def ft_B0_64 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 33, 160⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 41, 40⟩ .leafOk (.split 3 ⟨false, 122159, 250000⟩ .leafOk (.split 2 ⟨false, 77, 320⟩ .leafOk .leafOk))) .leafEmpty)))

private theorem fok_B0_64 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_64 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_65 : FiniteInitTree4 :=
  (.split 2 ⟨false, 33, 160⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ (.split 3 ⟨false, 116477, 250000⟩ .leafEmpty (.split 2 ⟨false, 77, 320⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 116477, 250000⟩ (.split 2 ⟨false, 77, 320⟩ .leafEmpty .leafOk) (.split 2 ⟨false, 77, 320⟩ .leafOk .leafOk))) .leafEmpty))

private theorem fok_B0_65 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } ft_B0_65 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_66 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ (.split 3 ⟨false, 122159, 250000⟩ .leafEmpty (.split 2 ⟨false, 11, 64⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 11, 64⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 11, 64⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty)

private theorem fok_B0_66 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 33, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_66 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_67 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 77, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 77, 320⟩ .leafOk .leafOk)) (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 77, 320⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty) .leafOk) (.split 2 ⟨false, 77, 320⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty) .leafOk))) .leafEmpty)

private theorem fok_B0_67 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 160⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_67 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_68 : FiniteInitTree4 := .split 2 ⟨false, 33, 160⟩ ft_B0_66 ft_B0_67

private theorem fok_B0_68 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_68 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 33, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 160⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_66 fok_B0_67

@[expose] def ft_B0_69 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ ft_B0_65 ft_B0_68

private theorem fok_B0_69 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_69 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_65 fok_B0_68

@[expose] def ft_B0_70 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ ft_B0_64 ft_B0_69

private theorem fok_B0_70 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_70 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_64 fok_B0_69

@[expose] def ft_B0_71 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ ft_B0_63 ft_B0_70

private theorem fok_B0_71 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_71 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_63 fok_B0_70

@[expose] def ft_B0_72 : FiniteInitTree4 := .split 2 ⟨false, 11, 80⟩ ft_B0_60 ft_B0_71

private theorem fok_B0_72 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_72 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 80⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_60 fok_B0_71

@[expose] def ft_B0_73 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 11, 32⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 59659, 125000⟩ (.split 2 ⟨false, 11, 32⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨false, 11, 32⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafOk) .leafEmpty)))

private theorem fok_B0_73 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_73 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_74 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 11, 32⟩ (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 41, 40⟩ .leafOk .leafOk) .leafEmpty)))

private theorem fok_B0_74 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_74 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_75 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 3 ⟨false, 116477, 250000⟩ .leafOk (.split 2 ⟨false, 99, 320⟩ .leafOk .leafOk))) .leafEmpty)

private theorem fok_B0_75 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } ft_B0_75 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_76 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 116477, 250000⟩ .leafEmpty (.split 2 ⟨false, 121, 320⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty)))))

private theorem fok_B0_76 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } ft_B0_76 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_77 : FiniteInitTree4 := .split 2 ⟨false, 11, 32⟩ ft_B0_75 ft_B0_76

private theorem fok_B0_77 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } ft_B0_77 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_75 fok_B0_76

@[expose] def ft_B0_78 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 4000000⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 99, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 99, 320⟩ .leafOk .leafOk))) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 122159, 250000⟩ .leafEmpty (.split 2 ⟨false, 99, 320⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty)))))

private theorem fok_B0_78 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_78 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_79 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)

private theorem fok_B0_79 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_79 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_80 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 121, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty (.split 3 ⟨false, 247159, 500000⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty)))

private theorem fok_B0_80 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_80 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_81 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 241477, 500000⟩ .leafEmpty (.split 2 ⟨false, 231, 640⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 231, 640⟩ .leafEmpty .leafOk) (.split 2 ⟨false, 231, 640⟩ .leafOk .leafOk))) .leafEmpty)

private theorem fok_B0_81 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 121, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_81 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_82 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 253, 640⟩ .leafOk .leafOk) (.split 2 ⟨false, 253, 640⟩ .leafOk .leafOk))) .leafEmpty)

private theorem fok_B0_82 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 121, 320⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_82 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_83 : FiniteInitTree4 := .split 2 ⟨false, 121, 320⟩ ft_B0_81 ft_B0_82

private theorem fok_B0_83 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_83 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 121, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 121, 320⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_81 fok_B0_82

@[expose] def ft_B0_84 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 247159, 500000⟩ (.split 2 ⟨false, 231, 640⟩ .leafOk .leafOk) .leafEmpty) (.split 3 ⟨false, 247159, 500000⟩ (.split 2 ⟨false, 231, 640⟩ (.split 1 ⟨false, 3292341, 16000000⟩ .leafEmpty .leafEmpty) .leafOk) .leafEmpty)) .leafEmpty)

private theorem fok_B0_84 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 121, 320⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } ft_B0_84 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_85 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ (.split 3 ⟨false, 247159, 500000⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 247159, 500000⟩ (.split 2 ⟨false, 253, 640⟩ .leafOk .leafOk) .leafEmpty)) .leafEmpty)

private theorem fok_B0_85 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 121, 320⟩, gu := ⟨false, 33, 80⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } ft_B0_85 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_86 : FiniteInitTree4 := .split 2 ⟨false, 121, 320⟩ ft_B0_84 ft_B0_85

private theorem fok_B0_86 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } ft_B0_86 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 121, 320⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 121, 320⟩, gu := ⟨false, 33, 80⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_84 fok_B0_85

@[expose] def ft_B0_87 : FiniteInitTree4 := .split 3 ⟨false, 122159, 250000⟩ ft_B0_83 ft_B0_86

private theorem fok_B0_87 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_87 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_83 fok_B0_86

@[expose] def ft_B0_88 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ ft_B0_80 ft_B0_87

private theorem fok_B0_88 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_88 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_80 fok_B0_87

@[expose] def ft_B0_89 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ ft_B0_79 ft_B0_88

private theorem fok_B0_89 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_89 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_79 fok_B0_88

@[expose] def ft_B0_90 : FiniteInitTree4 := .split 2 ⟨false, 11, 32⟩ ft_B0_78 ft_B0_89

private theorem fok_B0_90 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_90 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 32⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 32⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_78 fok_B0_89

@[expose] def ft_B0_91 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ ft_B0_77 ft_B0_90

private theorem fok_B0_91 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_91 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_77 fok_B0_90

@[expose] def ft_B0_92 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ ft_B0_74 ft_B0_91

private theorem fok_B0_92 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_92 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_74 fok_B0_91

@[expose] def ft_B0_93 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ ft_B0_73 ft_B0_92

private theorem fok_B0_93 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_93 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_73 fok_B0_92

@[expose] def ft_B0_94 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_94 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_94 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_95 : FiniteInitTree4 :=
  (.split 3 ⟨false, 59659, 125000⟩ .leafEmpty (.split 2 ⟨false, 77, 160⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty)))

private theorem fok_B0_95 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_95 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_96 : FiniteInitTree4 :=
  .leafOk

private theorem fok_B0_96 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } ft_B0_96 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_97 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 3 ⟨false, 116477, 250000⟩ .leafEmpty (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 47159, 100000⟩ .leafEmpty (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty))))))))

private theorem fok_B0_97 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } ft_B0_97 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_98 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ ft_B0_96 ft_B0_97

private theorem fok_B0_98 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } ft_B0_98 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_96 fok_B0_97

@[expose] def ft_B0_99 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_99 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } ft_B0_99 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_100 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_100 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } ft_B0_100 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_101 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_101 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨116477, 250000⟩ } ft_B0_101 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_102 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 47159, 100000⟩ .leafEmpty (.split 2 ⟨false, 319, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty .leafEmpty)))))

private theorem fok_B0_102 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ } ft_B0_102 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_103 : FiniteInitTree4 :=
  (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty (.split 3 ⟨false, 47159, 100000⟩ .leafEmpty (.split 2 ⟨false, 341, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem fok_B0_103 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ } ft_B0_103 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_104 : FiniteInitTree4 := .split 2 ⟨false, 33, 64⟩ ft_B0_102 ft_B0_103

private theorem fok_B0_104 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ } ft_B0_104 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_102 fok_B0_103

@[expose] def ft_B0_105 : FiniteInitTree4 := .split 3 ⟨false, 116477, 250000⟩ ft_B0_101 ft_B0_104

private theorem fok_B0_105 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } ft_B0_105 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨116477, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨116477, 250000⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_101 fok_B0_104

@[expose] def ft_B0_106 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ ft_B0_100 ft_B0_105

private theorem fok_B0_106 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } ft_B0_106 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_100 fok_B0_105

@[expose] def ft_B0_107 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ ft_B0_99 ft_B0_106

private theorem fok_B0_107 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } ft_B0_107 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_99 fok_B0_106

@[expose] def ft_B0_108 : FiniteInitTree4 := .split 2 ⟨false, 77, 160⟩ ft_B0_98 ft_B0_107

private theorem fok_B0_108 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ } ft_B0_108 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_98 fok_B0_107

@[expose] def ft_B0_109 : FiniteInitTree4 :=
  (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)

private theorem fok_B0_109 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_109 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_110 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)))

private theorem fok_B0_110 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_110 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_111 : FiniteInitTree4 :=
  (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)

private theorem fok_B0_111 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_111 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_112 : FiniteInitTree4 :=
  (.split 3 ⟨false, 241477, 500000⟩ .leafEmpty (.split 2 ⟨false, 55, 128⟩ .leafEmpty (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)))

private theorem fok_B0_112 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_112 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_113 : FiniteInitTree4 :=
  (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 55, 128⟩ .leafEmpty (.split 1 ⟨false, 759771, 3200000⟩ (.split 0 ⟨false, 35, 32⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 2 ⟨false, 55, 128⟩ .leafEmpty (.split 1 ⟨false, 759771, 3200000⟩ (.split 0 ⟨false, 35, 32⟩ .leafOk (.split 3 ⟨false, 97159, 200000⟩ .leafOk (.split 2 ⟨false, 561, 1280⟩ .leafOk .leafOk))) .leafEmpty)))

private theorem fok_B0_113 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_113 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_114 : FiniteInitTree4 := .split 0 ⟨false, 87, 80⟩ ft_B0_112 ft_B0_113

private theorem fok_B0_114 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_114 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_112 fok_B0_113

@[expose] def ft_B0_115 : FiniteInitTree4 := .split 1 ⟨false, 1772799, 8000000⟩ ft_B0_111 ft_B0_114

private theorem fok_B0_115 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_115 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_111 fok_B0_114

@[expose] def ft_B0_116 : FiniteInitTree4 :=
  (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)

private theorem fok_B0_116 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_116 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_117 : FiniteInitTree4 :=
  (.split 3 ⟨false, 241477, 500000⟩ (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty)))

private theorem fok_B0_117 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_117 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_118 : FiniteInitTree4 :=
  (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ (.split 0 ⟨false, 35, 32⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty))

private theorem fok_B0_118 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } ft_B0_118 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_119 : FiniteInitTree4 :=
  (.split 2 ⟨false, 297, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ (.split 0 ⟨false, 35, 32⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ (.split 0 ⟨false, 35, 32⟩ .leafOk .leafOk) (.split 0 ⟨false, 35, 32⟩ .leafEmpty (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 121, 256⟩ .leafEmpty (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty)) .leafEmpty))))

private theorem fok_B0_119 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } ft_B0_119 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_120 : FiniteInitTree4 := .split 3 ⟨false, 241477, 500000⟩ ft_B0_118 ft_B0_119

private theorem fok_B0_120 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_120 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_118 fok_B0_119

@[expose] def ft_B0_121 : FiniteInitTree4 := .split 0 ⟨false, 87, 80⟩ ft_B0_117 ft_B0_120

private theorem fok_B0_121 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_121 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_117 fok_B0_120

@[expose] def ft_B0_122 : FiniteInitTree4 := .split 1 ⟨false, 1772799, 8000000⟩ ft_B0_116 ft_B0_121

private theorem fok_B0_122 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_122 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_116 fok_B0_121

@[expose] def ft_B0_123 : FiniteInitTree4 := .split 2 ⟨false, 143, 320⟩ ft_B0_115 ft_B0_122

private theorem fok_B0_123 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_123 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 143, 320⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 143, 320⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_115 fok_B0_122

@[expose] def ft_B0_124 : FiniteInitTree4 :=
  (.split 2 ⟨false, 143, 320⟩ (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk (.split 3 ⟨false, 247159, 500000⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty))

private theorem fok_B0_124 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } ft_B0_124 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_125 : FiniteInitTree4 := .split 3 ⟨false, 122159, 250000⟩ ft_B0_123 ft_B0_124

private theorem fok_B0_125 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_125 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_123 fok_B0_124

@[expose] def ft_B0_126 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ ft_B0_110 ft_B0_125

private theorem fok_B0_126 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_126 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_110 fok_B0_125

@[expose] def ft_B0_127 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ ft_B0_109 ft_B0_126

private theorem fok_B0_127 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_127 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_109 fok_B0_126

@[expose] def ft_B0_128 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_128 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_128 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_129 : FiniteInitTree4 :=
  (.split 3 ⟨false, 122159, 250000⟩ (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty))

private theorem fok_B0_129 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_129 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_130 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_130 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_130 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_131 : FiniteInitTree4 :=
  (.split 2 ⟨false, 319, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty .leafEmpty))

private theorem fok_B0_131 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } ft_B0_131 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_132 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 3200000⟩ .leafOk (.split 0 ⟨false, 173, 160⟩ .leafEmpty (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 627, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty)) .leafEmpty)))

private theorem fok_B0_132 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } ft_B0_132 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_133 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty (.split 0 ⟨false, 173, 160⟩ .leafEmpty (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 649, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty .leafEmpty)) .leafEmpty)))

private theorem fok_B0_133 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } ft_B0_133 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_134 : FiniteInitTree4 := .split 2 ⟨false, 319, 640⟩ ft_B0_132 ft_B0_133

private theorem fok_B0_134 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } ft_B0_134 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_132 fok_B0_133

@[expose] def ft_B0_135 : FiniteInitTree4 := .split 3 ⟨false, 241477, 500000⟩ ft_B0_131 ft_B0_134

private theorem fok_B0_135 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_135 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_131 fok_B0_134

@[expose] def ft_B0_136 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 3200000⟩ .leafOk (.split 0 ⟨false, 35, 32⟩ (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 627, 1280⟩ .leafEmpty (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty))) (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 627, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty)))))

private theorem fok_B0_136 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } ft_B0_136 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_137 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_137 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } ft_B0_137 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_138 : FiniteInitTree4 :=
  (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 649, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty .leafEmpty)))

private theorem fok_B0_138 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨35, 32⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } ft_B0_138 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_139 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_139 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨480113, 1000000⟩ } ft_B0_139 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_140 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk (.split 0 ⟨false, 351, 320⟩ .leafEmpty (.split 3 ⟨false, 963067, 2000000⟩ .leafEmpty (.split 2 ⟨false, 1287, 2560⟩ .leafEmpty (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)))))

private theorem fok_B0_140 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨480113, 1000000⟩, mu := ⟨241477, 500000⟩ } ft_B0_140 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_141 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk (.split 0 ⟨false, 351, 320⟩ .leafEmpty (.split 3 ⟨false, 963067, 2000000⟩ .leafEmpty (.split 2 ⟨false, 1309, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)))))

private theorem fok_B0_141 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨480113, 1000000⟩, mu := ⟨241477, 500000⟩ } ft_B0_141 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_142 : FiniteInitTree4 := .split 2 ⟨false, 649, 1280⟩ ft_B0_140 ft_B0_141

private theorem fok_B0_142 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨480113, 1000000⟩, mu := ⟨241477, 500000⟩ } ft_B0_142 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨480113, 1000000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨480113, 1000000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_140 fok_B0_141

@[expose] def ft_B0_143 : FiniteInitTree4 := .split 3 ⟨false, 480113, 1000000⟩ ft_B0_139 ft_B0_142

private theorem fok_B0_143 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } ft_B0_143 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨480113, 1000000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨480113, 1000000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_139 fok_B0_142

@[expose] def ft_B0_144 : FiniteInitTree4 := .split 0 ⟨false, 35, 32⟩ ft_B0_138 ft_B0_143

private theorem fok_B0_144 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } ft_B0_144 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨35, 32⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_138 fok_B0_143

@[expose] def ft_B0_145 : FiniteInitTree4 := .split 1 ⟨false, 759771, 3200000⟩ ft_B0_137 ft_B0_144

private theorem fok_B0_145 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } ft_B0_145 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_137 fok_B0_144

@[expose] def ft_B0_146 : FiniteInitTree4 := .split 2 ⟨false, 319, 640⟩ ft_B0_136 ft_B0_145

private theorem fok_B0_146 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } ft_B0_146 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_136 fok_B0_145

@[expose] def ft_B0_147 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 3200000⟩ .leafOk (.split 0 ⟨false, 35, 32⟩ (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 627, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 627, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk .leafEmpty)) .leafEmpty)))

private theorem fok_B0_147 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } ft_B0_147 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_148 : FiniteInitTree4 :=
  .leafOk

private theorem fok_B0_148 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } ft_B0_148 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_149 : FiniteInitTree4 :=
  (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 649, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk (.split 0 ⟨false, 349, 320⟩ .leafEmpty (.split 3 ⟨false, 968749, 2000000⟩ .leafEmpty (.split 2 ⟨false, 1287, 2560⟩ .leafEmpty .leafOk)))) (.split 1 ⟨false, 7850967, 32000000⟩ .leafOk (.split 0 ⟨false, 349, 320⟩ .leafEmpty (.split 3 ⟨false, 968749, 2000000⟩ .leafEmpty (.split 2 ⟨false, 1309, 2560⟩ .leafOk .leafOk))))) .leafEmpty)

private theorem fok_B0_149 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨35, 32⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } ft_B0_149 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_150 : FiniteInitTree4 :=
  .leafOk

private theorem fok_B0_150 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 7850967, 32000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } ft_B0_150 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_151 : FiniteInitTree4 :=
  (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1287, 2560⟩ .leafEmpty (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 1287, 2560⟩ .leafEmpty (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)))

private theorem fok_B0_151 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨351, 320⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } ft_B0_151 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_152 : FiniteInitTree4 :=
  (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1287, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 1287, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)))

private theorem fok_B0_152 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨351, 320⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } ft_B0_152 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_153 : FiniteInitTree4 := .split 0 ⟨false, 351, 320⟩ ft_B0_151 ft_B0_152

private theorem fok_B0_153 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } ft_B0_153 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨351, 320⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨351, 320⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_151 fok_B0_152

@[expose] def ft_B0_154 : FiniteInitTree4 := .split 1 ⟨false, 7850967, 32000000⟩ ft_B0_150 ft_B0_153

private theorem fok_B0_154 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } ft_B0_154 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 7850967, 32000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_150 fok_B0_153

@[expose] def ft_B0_155 : FiniteInitTree4 :=
  .leafOk

private theorem fok_B0_155 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 7850967, 32000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } ft_B0_155 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_156 : FiniteInitTree4 :=
  (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1309, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1309, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) .leafOk))

private theorem fok_B0_156 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨351, 320⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } ft_B0_156 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_157 : FiniteInitTree4 :=
  (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1309, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafOk)) (.split 2 ⟨false, 1309, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty)))

private theorem fok_B0_157 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨351, 320⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } ft_B0_157 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_158 : FiniteInitTree4 := .split 0 ⟨false, 351, 320⟩ ft_B0_156 ft_B0_157

private theorem fok_B0_158 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } ft_B0_158 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨351, 320⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨351, 320⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_156 fok_B0_157

@[expose] def ft_B0_159 : FiniteInitTree4 := .split 1 ⟨false, 7850967, 32000000⟩ ft_B0_155 ft_B0_158

private theorem fok_B0_159 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } ft_B0_159 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 7850967, 32000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 7850967, 32000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_155 fok_B0_158

@[expose] def ft_B0_160 : FiniteInitTree4 := .split 2 ⟨false, 649, 1280⟩ ft_B0_154 ft_B0_159

private theorem fok_B0_160 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } ft_B0_160 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 649, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 649, 1280⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_154 fok_B0_159

@[expose] def ft_B0_161 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_161 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨97159, 200000⟩, mu := ⟨122159, 250000⟩ } ft_B0_161 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_162 : FiniteInitTree4 := .split 3 ⟨false, 97159, 200000⟩ ft_B0_160 ft_B0_161

private theorem fok_B0_162 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } ft_B0_162 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨97159, 200000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_160 fok_B0_161

@[expose] def ft_B0_163 : FiniteInitTree4 := .split 0 ⟨false, 35, 32⟩ ft_B0_149 ft_B0_162

private theorem fok_B0_163 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } ft_B0_163 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨35, 32⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_149 fok_B0_162

@[expose] def ft_B0_164 : FiniteInitTree4 := .split 1 ⟨false, 759771, 3200000⟩ ft_B0_148 ft_B0_163

private theorem fok_B0_164 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } ft_B0_164 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_148 fok_B0_163

@[expose] def ft_B0_165 : FiniteInitTree4 := .split 2 ⟨false, 319, 640⟩ ft_B0_147 ft_B0_164

private theorem fok_B0_165 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } ft_B0_165 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 319, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 319, 640⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_147 fok_B0_164

@[expose] def ft_B0_166 : FiniteInitTree4 := .split 3 ⟨false, 241477, 500000⟩ ft_B0_146 ft_B0_165

private theorem fok_B0_166 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_166 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_146 fok_B0_165

@[expose] def ft_B0_167 : FiniteInitTree4 := .split 0 ⟨false, 87, 80⟩ ft_B0_135 ft_B0_166

private theorem fok_B0_167 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_167 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_135 fok_B0_166

@[expose] def ft_B0_168 : FiniteInitTree4 := .split 1 ⟨false, 1772799, 8000000⟩ ft_B0_130 ft_B0_167

private theorem fok_B0_168 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_168 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_130 fok_B0_167

@[expose] def ft_B0_169 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_169 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_169 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_170 : FiniteInitTree4 :=
  (.split 3 ⟨false, 241477, 500000⟩ .leafEmpty (.split 2 ⟨false, 341, 640⟩ (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty .leafEmpty) .leafEmpty))

private theorem fok_B0_170 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_170 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_171 : FiniteInitTree4 :=
  (.split 1 ⟨false, 759771, 3200000⟩ .leafEmpty (.split 0 ⟨false, 35, 32⟩ (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 671, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 480113, 1000000⟩ .leafEmpty (.split 2 ⟨false, 671, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty (.split 0 ⟨false, 351, 320⟩ .leafEmpty (.split 3 ⟨false, 963067, 2000000⟩ .leafEmpty (.split 2 ⟨false, 1331, 2560⟩ .leafOk .leafOk)))) .leafEmpty))))

private theorem fok_B0_171 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } ft_B0_171 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_172 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_172 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 341, 640⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } ft_B0_172 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_173 : FiniteInitTree4 := .split 2 ⟨false, 341, 640⟩ ft_B0_171 ft_B0_172

private theorem fok_B0_173 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ } ft_B0_173 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 341, 640⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_171 fok_B0_172

@[expose] def ft_B0_174 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_174 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } ft_B0_174 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_175 : FiniteInitTree4 :=
  (.split 3 ⟨false, 97159, 200000⟩ (.split 2 ⟨false, 671, 1280⟩ (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty (.split 0 ⟨false, 349, 320⟩ .leafEmpty .leafOk)) .leafEmpty) .leafEmpty)

private theorem fok_B0_175 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨35, 32⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } ft_B0_175 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_176 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty (.split 0 ⟨false, 351, 320⟩ (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1331, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1331, 2560⟩ .leafOk .leafOk)) (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1331, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 1331, 2560⟩ (.split 1 ⟨false, 15955191, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15955191, 64000000⟩ .leafEmpty .leafEmpty)))))

private theorem fok_B0_176 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 671, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } ft_B0_176 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_177 : FiniteInitTree4 :=
  (.split 1 ⟨false, 7850967, 32000000⟩ .leafEmpty (.split 0 ⟨false, 351, 320⟩ .leafEmpty (.split 3 ⟨false, 968749, 2000000⟩ (.split 2 ⟨false, 1353, 2560⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 1353, 2560⟩ .leafOk .leafEmpty))))

private theorem fok_B0_177 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 671, 1280⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } ft_B0_177 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_178 : FiniteInitTree4 := .split 2 ⟨false, 671, 1280⟩ ft_B0_176 ft_B0_177

private theorem fok_B0_178 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ } ft_B0_178 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 671, 1280⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 671, 1280⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_176 fok_B0_177

@[expose] def ft_B0_179 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_179 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨97159, 200000⟩, mu := ⟨122159, 250000⟩ } ft_B0_179 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_180 : FiniteInitTree4 := .split 3 ⟨false, 97159, 200000⟩ ft_B0_178 ft_B0_179

private theorem fok_B0_180 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } ft_B0_180 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨97159, 200000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨97159, 200000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_178 fok_B0_179

@[expose] def ft_B0_181 : FiniteInitTree4 := .split 0 ⟨false, 35, 32⟩ ft_B0_175 ft_B0_180

private theorem fok_B0_181 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } ft_B0_181 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨35, 32⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨35, 32⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_175 fok_B0_180

@[expose] def ft_B0_182 : FiniteInitTree4 := .split 1 ⟨false, 759771, 3200000⟩ ft_B0_174 ft_B0_181

private theorem fok_B0_182 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } ft_B0_182 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 759771, 3200000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 3200000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_174 fok_B0_181

@[expose] def ft_B0_183 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_183 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 341, 640⟩, gu := ⟨false, 11, 20⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } ft_B0_183 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_184 : FiniteInitTree4 := .split 2 ⟨false, 341, 640⟩ ft_B0_182 ft_B0_183

private theorem fok_B0_184 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ } ft_B0_184 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 341, 640⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 341, 640⟩, gu := ⟨false, 11, 20⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_182 fok_B0_183

@[expose] def ft_B0_185 : FiniteInitTree4 := .split 3 ⟨false, 241477, 500000⟩ ft_B0_173 ft_B0_184

private theorem fok_B0_185 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_185 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨241477, 500000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨241477, 500000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_173 fok_B0_184

@[expose] def ft_B0_186 : FiniteInitTree4 := .split 0 ⟨false, 87, 80⟩ ft_B0_170 ft_B0_185

private theorem fok_B0_186 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_186 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨87, 80⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨87, 80⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_170 fok_B0_185

@[expose] def ft_B0_187 : FiniteInitTree4 := .split 1 ⟨false, 1772799, 8000000⟩ ft_B0_169 ft_B0_186

private theorem fok_B0_187 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_187 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 1772799, 8000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 1772799, 8000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_169 fok_B0_186

@[expose] def ft_B0_188 : FiniteInitTree4 := .split 2 ⟨false, 33, 64⟩ ft_B0_168 ft_B0_187

private theorem fok_B0_188 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ } ft_B0_188 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 33, 64⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 64⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_168 fok_B0_187

@[expose] def ft_B0_189 : FiniteInitTree4 :=
  (.split 2 ⟨false, 33, 64⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty))

private theorem fok_B0_189 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ } ft_B0_189 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_190 : FiniteInitTree4 := .split 3 ⟨false, 122159, 250000⟩ ft_B0_188 ft_B0_189

private theorem fok_B0_190 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_190 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨122159, 250000⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨122159, 250000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_188 fok_B0_189

@[expose] def ft_B0_191 : FiniteInitTree4 := .split 0 ⟨false, 43, 40⟩ ft_B0_129 ft_B0_190

private theorem fok_B0_191 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_191 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨43, 40⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨43, 40⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_129 fok_B0_190

@[expose] def ft_B0_192 : FiniteInitTree4 := .split 1 ⟨false, 759771, 4000000⟩ ft_B0_128 ft_B0_191

private theorem fok_B0_192 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_192 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 759771, 4000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 759771, 4000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_128 fok_B0_191

@[expose] def ft_B0_193 : FiniteInitTree4 := .split 2 ⟨false, 77, 160⟩ ft_B0_127 ft_B0_192

private theorem fok_B0_193 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ } ft_B0_193 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 77, 160⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 77, 160⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_127 fok_B0_192

@[expose] def ft_B0_194 : FiniteInitTree4 := .split 3 ⟨false, 59659, 125000⟩ ft_B0_108 ft_B0_193

private theorem fok_B0_194 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_194 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨59659, 125000⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨59659, 125000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_108 fok_B0_193

@[expose] def ft_B0_195 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ ft_B0_95 ft_B0_194

private theorem fok_B0_195 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_195 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_95 fok_B0_194

@[expose] def ft_B0_196 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ ft_B0_94 ft_B0_195

private theorem fok_B0_196 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_196 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_94 fok_B0_195

@[expose] def ft_B0_197 : FiniteInitTree4 := .split 2 ⟨false, 33, 80⟩ ft_B0_93 ft_B0_196

private theorem fok_B0_197 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_197 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 33, 80⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 33, 80⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_93 fok_B0_196

@[expose] def ft_B0_198 : FiniteInitTree4 := .split 2 ⟨false, 11, 40⟩ ft_B0_72 ft_B0_197

private theorem fok_B0_198 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_198 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 40⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 40⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_72 fok_B0_197

@[expose] def ft_B0_199 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_B0_199 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 20⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_199 = true := by
  prawitz_kernel_rfl

@[expose] def ft_B0_200 : FiniteInitTree4 := .split 2 ⟨false, 11, 20⟩ ft_B0_198 ft_B0_199

private theorem fok_B0_200 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_200 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 20⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 11, 20⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_198 fok_B0_199

@[expose] def ft_B0_201 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ ft_B0_55 ft_B0_200

private theorem fok_B0_201 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_201 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_55 fok_B0_200

@[expose] def ft_B0_202 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ ft_B0_44 ft_B0_201

theorem fok_B0_202 :
    checkInitExportTree15To19 14 ki_B0 rneg_B0 rpos_B0 rmax_B0 c0_B0 cap_B0 (some ⟨⟨false, 1051746370684611092⟩, ⟨false, 1051746370684611093⟩⟩) (some ⟨false, 1063041035379782346⟩) hcS_B0 ⟨false, 1051781108209544896⟩ ⟨false, 1063018495764367281⟩ exports_B0 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ } ft_B0_202 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 11, 10⟩, gu := ⟨false, 0, 1⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 11, 10⟩, ml := ⟨28409, 62500⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_B0_44 fok_B0_201

end BerryEsseen.Data.Finite12To14.Floor14

end
