module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor13.InitBNDefs

public section

namespace BerryEsseen.Data.Finite12To14.Floor13

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_0 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_BN_0 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_0 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1 : FiniteInitTree4 :=
  (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 32⟩ .leafEmpty (.split 3 ⟨false, 902173, 2000000⟩ .leafEmpty (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 207, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty)) .leafEmpty))) .leafEmpty)

private theorem fok_BN_1 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2 : FiniteInitTree4 :=
  (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 32⟩ .leafEmpty (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 207, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 207, 320⟩ .leafOk (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) .leafEmpty))) .leafEmpty)

private theorem fok_BN_2 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_2 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ ft_BN_1 ft_BN_2

private theorem fok_BN_3 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_3 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1 fok_BN_2

@[expose] def ft_BN_4 : FiniteInitTree4 := .split 2 ⟨true, 69, 80⟩ ft_BN_0 ft_BN_3

private theorem fok_BN_4 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_4 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_0 fok_BN_3

@[expose] def ft_BN_5 : FiniteInitTree4 :=
  (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨true, 161, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 161, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk)) (.split 2 ⟨true, 161, 320⟩ .leafOk (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))))

private theorem fok_BN_5 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_5 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6 : FiniteInitTree4 :=
  (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨true, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk))) (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨true, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))))

private theorem fok_BN_6 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_6 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7 : FiniteInitTree4 := .split 2 ⟨true, 69, 160⟩ ft_BN_5 ft_BN_6

private theorem fok_BN_7 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_7 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5 fok_BN_6

@[expose] def ft_BN_8 : FiniteInitTree4 :=
  (.split 2 ⟨true, 69, 160⟩ .leafEmpty (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 23, 64⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 23, 64⟩ .leafOk .leafOk) .leafEmpty)))

private theorem fok_BN_8 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_8 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_9 : FiniteInitTree4 := .split 1 ⟨true, 307221, 2000000⟩ ft_BN_7 ft_BN_8

private theorem fok_BN_9 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_9 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7 fok_BN_8

@[expose] def ft_BN_10 : FiniteInitTree4 :=
  (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 161, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) (.split 2 ⟨true, 161, 320⟩ .leafOk .leafOk)) (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 161, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) (.split 2 ⟨true, 161, 320⟩ .leafOk .leafOk)))

private theorem fok_BN_10 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_10 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_11 : FiniteInitTree4 :=
  (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk) .leafEmpty) (.split 2 ⟨true, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)))

private theorem fok_BN_11 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_11 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_12 : FiniteInitTree4 :=
  (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨true, 23, 64⟩ .leafOk (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)))

private theorem fok_BN_12 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_12 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_13 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ ft_BN_11 ft_BN_12

private theorem fok_BN_13 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_13 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_11 fok_BN_12

@[expose] def ft_BN_14 : FiniteInitTree4 := .split 2 ⟨true, 69, 160⟩ ft_BN_10 ft_BN_13

private theorem fok_BN_14 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_14 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_10 fok_BN_13

@[expose] def ft_BN_15 : FiniteInitTree4 :=
  (.split 2 ⟨true, 69, 160⟩ (.split 3 ⟨false, 967391, 2000000⟩ .leafEmpty (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 23, 64⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 23, 64⟩ .leafOk .leafOk) (.split 2 ⟨true, 23, 64⟩ .leafEmpty .leafOk))))

private theorem fok_BN_15 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_15 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_16 : FiniteInitTree4 := .split 1 ⟨true, 307221, 2000000⟩ ft_BN_14 ft_BN_15

private theorem fok_BN_16 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_16 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_14 fok_BN_15

@[expose] def ft_BN_17 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ ft_BN_9 ft_BN_16

private theorem fok_BN_17 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_17 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_9 fok_BN_16

@[expose] def ft_BN_18 : FiniteInitTree4 :=
  (.split 2 ⟨true, 23, 160⟩ (.split 3 ⟨false, 902173, 2000000⟩ .leafEmpty (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨true, 69, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk) .leafEmpty))) .leafEmpty)

private theorem fok_BN_18 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_18 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_19 : FiniteInitTree4 :=
  (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 69, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) (.split 2 ⟨true, 69, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))) (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 69, 320⟩ .leafOk (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) (.split 2 ⟨true, 69, 320⟩ .leafOk .leafOk)))

private theorem fok_BN_19 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_19 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_20 : FiniteInitTree4 :=
  (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 23, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk) .leafEmpty) (.split 2 ⟨true, 23, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))) (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 23, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨true, 23, 320⟩ .leafOk .leafOk)))

private theorem fok_BN_20 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_20 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_21 : FiniteInitTree4 := .split 2 ⟨true, 23, 160⟩ ft_BN_19 ft_BN_20

private theorem fok_BN_21 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_21 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_19 fok_BN_20

@[expose] def ft_BN_22 : FiniteInitTree4 := .split 1 ⟨true, 307221, 2000000⟩ ft_BN_18 ft_BN_21

private theorem fok_BN_22 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_22 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_18 fok_BN_21

@[expose] def ft_BN_23 : FiniteInitTree4 :=
  (.split 2 ⟨true, 23, 160⟩ (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨true, 69, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨true, 69, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty)))) .leafEmpty)

private theorem fok_BN_23 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_23 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_24 : FiniteInitTree4 :=
  (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 69, 320⟩ .leafOk .leafOk) (.split 2 ⟨true, 69, 320⟩ .leafOk .leafOk)) (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 69, 320⟩ .leafOk .leafOk) (.split 2 ⟨true, 69, 320⟩ .leafOk .leafOk)))

private theorem fok_BN_24 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_24 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_25 : FiniteInitTree4 :=
  (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 23, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨true, 23, 320⟩ .leafOk .leafOk)) (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 23, 320⟩ .leafOk .leafOk) (.split 2 ⟨true, 23, 320⟩ .leafOk .leafOk)))

private theorem fok_BN_25 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_25 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_26 : FiniteInitTree4 := .split 2 ⟨true, 23, 160⟩ ft_BN_24 ft_BN_25

private theorem fok_BN_26 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_26 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_24 fok_BN_25

@[expose] def ft_BN_27 : FiniteInitTree4 := .split 1 ⟨true, 307221, 2000000⟩ ft_BN_23 ft_BN_26

private theorem fok_BN_27 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_27 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_23 fok_BN_26

@[expose] def ft_BN_28 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ ft_BN_22 ft_BN_27

private theorem fok_BN_28 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_28 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_22 fok_BN_27

@[expose] def ft_BN_29 : FiniteInitTree4 := .split 2 ⟨true, 23, 80⟩ ft_BN_17 ft_BN_28

private theorem fok_BN_29 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_29 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_17 fok_BN_28

@[expose] def ft_BN_30 : FiniteInitTree4 := .split 2 ⟨true, 23, 40⟩ ft_BN_4 ft_BN_29

private theorem fok_BN_30 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_30 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4 fok_BN_29

@[expose] def ft_BN_31 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_BN_31 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_31 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_32 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_BN_32 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_32 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_33 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ .leafEmpty (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 23, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 23, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) .leafEmpty))) .leafEmpty)

private theorem fok_BN_33 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_33 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_34 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 2 ⟨true, 23, 160⟩ (.split 3 ⟨false, 967391, 2000000⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 23, 320⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 23, 320⟩ .leafOk .leafOk) .leafEmpty))) .leafEmpty)

private theorem fok_BN_34 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_34 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_35 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ ft_BN_33 ft_BN_34

private theorem fok_BN_35 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_35 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_33 fok_BN_34

@[expose] def ft_BN_36 : FiniteInitTree4 := .split 2 ⟨true, 23, 80⟩ ft_BN_32 ft_BN_35

private theorem fok_BN_36 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_36 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_32 fok_BN_35

@[expose] def ft_BN_37 : FiniteInitTree4 := .split 2 ⟨true, 23, 40⟩ ft_BN_31 ft_BN_36

private theorem fok_BN_37 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_37 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_31 fok_BN_36

@[expose] def ft_BN_38 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ ft_BN_30 ft_BN_37

private theorem fok_BN_38 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_38 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_30 fok_BN_37

@[expose] def ft_BN_39 : FiniteInitTree4 :=
  (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 2 ⟨false, 23, 160⟩ (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 23, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 23, 320⟩ .leafOk .leafOk))) .leafEmpty))

private theorem fok_BN_39 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_39 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_40 : FiniteInitTree4 :=
  (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 2 ⟨false, 23, 160⟩ (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 23, 320⟩ .leafOk .leafOk)) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 967391, 2000000⟩ .leafEmpty (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty))))

private theorem fok_BN_40 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_40 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_41 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ ft_BN_39 ft_BN_40

private theorem fok_BN_41 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_41 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_39 fok_BN_40

@[expose] def ft_BN_42 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_BN_42 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_42 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_43 : FiniteInitTree4 := .split 2 ⟨false, 23, 80⟩ ft_BN_41 ft_BN_42

private theorem fok_BN_43 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_43 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_41 fok_BN_42

@[expose] def ft_BN_44 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_BN_44 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_44 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_45 : FiniteInitTree4 := .split 2 ⟨false, 23, 40⟩ ft_BN_43 ft_BN_44

private theorem fok_BN_45 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_45 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_43 fok_BN_44

@[expose] def ft_BN_46 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 23, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) (.split 2 ⟨false, 23, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk)))

private theorem fok_BN_46 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_46 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_47 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 23, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) (.split 2 ⟨false, 23, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)))

private theorem fok_BN_47 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_47 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_48 : FiniteInitTree4 := .split 3 ⟨false, 902173, 2000000⟩ ft_BN_46 ft_BN_47

private theorem fok_BN_48 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_48 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_46 fok_BN_47

@[expose] def ft_BN_49 : FiniteInitTree4 :=
  (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 69, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 69, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafOk)))

private theorem fok_BN_49 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_49 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_50 : FiniteInitTree4 := .split 2 ⟨false, 23, 160⟩ ft_BN_48 ft_BN_49

private theorem fok_BN_50 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_50 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_48 fok_BN_49

@[expose] def ft_BN_51 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 160⟩ .leafEmpty (.split 3 ⟨false, 902173, 2000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty)))

private theorem fok_BN_51 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_51 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_52 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ ft_BN_50 ft_BN_51

private theorem fok_BN_52 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_52 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_50 fok_BN_51

@[expose] def ft_BN_53 : FiniteInitTree4 :=
  (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafOk (.split 2 ⟨false, 23, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))) (.split 1 ⟨false, 307221, 4000000⟩ .leafOk (.split 2 ⟨false, 23, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))))

private theorem fok_BN_53 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_53 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_54 : FiniteInitTree4 :=
  (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafOk (.split 2 ⟨false, 69, 320⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 4000000⟩ .leafOk (.split 2 ⟨false, 69, 320⟩ .leafOk .leafOk)))

private theorem fok_BN_54 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_54 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_55 : FiniteInitTree4 := .split 2 ⟨false, 23, 160⟩ ft_BN_53 ft_BN_54

private theorem fok_BN_55 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_55 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_53 fok_BN_54

@[expose] def ft_BN_56 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_BN_56 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_56 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_57 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1902173, 4000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty)

private theorem fok_BN_57 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_57 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_58 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 69, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)

private theorem fok_BN_58 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_58 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_59 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ ft_BN_57 ft_BN_58

private theorem fok_BN_59 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_59 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_57 fok_BN_58

@[expose] def ft_BN_60 : FiniteInitTree4 := .split 2 ⟨false, 23, 160⟩ ft_BN_56 ft_BN_59

private theorem fok_BN_60 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_60 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_56 fok_BN_59

@[expose] def ft_BN_61 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ ft_BN_55 ft_BN_60

private theorem fok_BN_61 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_61 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_55 fok_BN_60

@[expose] def ft_BN_62 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ ft_BN_52 ft_BN_61

private theorem fok_BN_62 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_62 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_52 fok_BN_61

@[expose] def ft_BN_63 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 160⟩ (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 23, 64⟩ .leafOk (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk)))) .leafEmpty)

private theorem fok_BN_63 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_63 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_64 : FiniteInitTree4 :=
  (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) .leafEmpty))

private theorem fok_BN_64 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_64 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_65 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 161, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty)

private theorem fok_BN_65 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_65 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_66 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk))

private theorem fok_BN_66 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_66 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_67 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafEmpty .leafOk) .leafEmpty)))

private theorem fok_BN_67 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_67 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_68 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk) (.split 2 ⟨false, 69, 128⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))))))

private theorem fok_BN_68 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_68 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_69 : FiniteInitTree4 := .split 2 ⟨false, 161, 320⟩ ft_BN_67 ft_BN_68

private theorem fok_BN_69 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_69 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_67 fok_BN_68

@[expose] def ft_BN_70 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ ft_BN_66 ft_BN_69

private theorem fok_BN_70 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_70 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_66 fok_BN_69

@[expose] def ft_BN_71 : FiniteInitTree4 := .split 3 ⟨false, 902173, 2000000⟩ ft_BN_65 ft_BN_70

private theorem fok_BN_71 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_71 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_65 fok_BN_70

@[expose] def ft_BN_72 : FiniteInitTree4 := .split 2 ⟨false, 69, 160⟩ ft_BN_64 ft_BN_71

private theorem fok_BN_72 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_72 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_64 fok_BN_71

@[expose] def ft_BN_73 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ ft_BN_63 ft_BN_72

private theorem fok_BN_73 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_73 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_63 fok_BN_72

@[expose] def ft_BN_74 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 160⟩ (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty .leafOk) .leafOk) .leafOk)

private theorem fok_BN_74 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_74 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_75 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) (.split 2 ⟨false, 23, 64⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1902173, 4000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 253, 640⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk)) .leafEmpty)))))

private theorem fok_BN_75 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_75 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_76 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))

private theorem fok_BN_76 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_76 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_77 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 64⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)))

private theorem fok_BN_77 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_77 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_78 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ ft_BN_76 ft_BN_77

private theorem fok_BN_78 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_78 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_76 fok_BN_77

@[expose] def ft_BN_79 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ ft_BN_75 ft_BN_78

private theorem fok_BN_79 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_79 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_75 fok_BN_78

@[expose] def ft_BN_80 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))

private theorem fok_BN_80 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_80 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_81 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty))

private theorem fok_BN_81 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_81 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_82 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafOk) .leafEmpty))

private theorem fok_BN_82 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_82 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_83 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_81 ft_BN_82

private theorem fok_BN_83 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_83 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_81 fok_BN_82

@[expose] def ft_BN_84 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 69, 128⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty))))))

private theorem fok_BN_84 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_84 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_85 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk) (.split 2 ⟨false, 69, 128⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))))

private theorem fok_BN_85 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_85 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_86 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk)

private theorem fok_BN_86 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_86 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_87 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty)))

private theorem fok_BN_87 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_87 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_88 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))

private theorem fok_BN_88 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_88 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_89 : FiniteInitTree4 := .split 2 ⟨false, 69, 128⟩ ft_BN_87 ft_BN_88

private theorem fok_BN_89 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_89 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_87 fok_BN_88

@[expose] def ft_BN_90 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 8000000⟩ ft_BN_86 ft_BN_89

private theorem fok_BN_90 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_90 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_86 fok_BN_89

@[expose] def ft_BN_91 : FiniteInitTree4 := .split 3 ⟨false, 1902173, 4000000⟩ ft_BN_85 ft_BN_90

private theorem fok_BN_91 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_91 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_85 fok_BN_90

@[expose] def ft_BN_92 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_84 ft_BN_91

private theorem fok_BN_92 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_92 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_84 fok_BN_91

@[expose] def ft_BN_93 : FiniteInitTree4 := .split 2 ⟨false, 161, 320⟩ ft_BN_83 ft_BN_92

private theorem fok_BN_93 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_93 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_83 fok_BN_92

@[expose] def ft_BN_94 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ ft_BN_80 ft_BN_93

private theorem fok_BN_94 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_94 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_80 fok_BN_93

@[expose] def ft_BN_95 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 320⟩ .leafOk .leafOk)

private theorem fok_BN_95 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_95 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_96 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 299, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafOk) .leafEmpty) .leafEmpty))

private theorem fok_BN_96 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_96 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_97 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 69, 128⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty))

private theorem fok_BN_97 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_97 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_98 : FiniteInitTree4 := .split 2 ⟨false, 161, 320⟩ ft_BN_96 ft_BN_97

private theorem fok_BN_98 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_98 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 161, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_96 fok_BN_97

@[expose] def ft_BN_99 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ ft_BN_95 ft_BN_98

private theorem fok_BN_99 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_99 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_95 fok_BN_98

@[expose] def ft_BN_100 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ ft_BN_94 ft_BN_99

private theorem fok_BN_100 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_100 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_94 fok_BN_99

@[expose] def ft_BN_101 : FiniteInitTree4 := .split 2 ⟨false, 69, 160⟩ ft_BN_79 ft_BN_100

private theorem fok_BN_101 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_101 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 160⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_79 fok_BN_100

@[expose] def ft_BN_102 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ ft_BN_74 ft_BN_101

private theorem fok_BN_102 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_102 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_74 fok_BN_101

@[expose] def ft_BN_103 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ ft_BN_73 ft_BN_102

private theorem fok_BN_103 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_103 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_73 fok_BN_102

@[expose] def ft_BN_104 : FiniteInitTree4 := .split 2 ⟨false, 23, 80⟩ ft_BN_62 ft_BN_103

private theorem fok_BN_104 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_104 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_62 fok_BN_103

@[expose] def ft_BN_105 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_BN_105 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_105 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_106 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty .leafEmpty)

private theorem fok_BN_106 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_106 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_107 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_BN_107 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_107 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_108 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk (.split 2 ⟨false, 391, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty)))))))

private theorem fok_BN_108 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_108 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_109 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_BN_109 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_109 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_110 : FiniteInitTree4 := .split 2 ⟨false, 207, 320⟩ ft_BN_108 ft_BN_109

private theorem fok_BN_110 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_110 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_108 fok_BN_109

@[expose] def ft_BN_111 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ ft_BN_107 ft_BN_110

private theorem fok_BN_111 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_111 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_107 fok_BN_110

@[expose] def ft_BN_112 : FiniteInitTree4 := .split 3 ⟨false, 902173, 2000000⟩ ft_BN_106 ft_BN_111

private theorem fok_BN_112 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_112 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_106 fok_BN_111

@[expose] def ft_BN_113 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_BN_113 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_113 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_114 : FiniteInitTree4 := .split 2 ⟨false, 23, 32⟩ ft_BN_112 ft_BN_113

private theorem fok_BN_114 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_114 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_112 fok_BN_113

@[expose] def ft_BN_115 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ ft_BN_105 ft_BN_114

private theorem fok_BN_115 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_115 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_105 fok_BN_114

@[expose] def ft_BN_116 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_BN_116 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_116 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_117 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_BN_117 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_117 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_118 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty (.split 2 ⟨false, 391, 640⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk))))

private theorem fok_BN_118 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_118 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_119 : FiniteInitTree4 :=
  .leafOk

private theorem fok_BN_119 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_119 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_120 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ .leafEmpty .leafOk))))

private theorem fok_BN_120 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_120 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_121 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ .leafOk (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 161, 256⟩ .leafOk .leafOk))))

private theorem fok_BN_121 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_121 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_122 : FiniteInitTree4 := .split 2 ⟨false, 391, 640⟩ ft_BN_120 ft_BN_121

private theorem fok_BN_122 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_122 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_120 fok_BN_121

@[expose] def ft_BN_123 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 8000000⟩ ft_BN_119 ft_BN_122

private theorem fok_BN_123 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_123 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_119 fok_BN_122

@[expose] def ft_BN_124 : FiniteInitTree4 :=
  .leafOk

private theorem fok_BN_124 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_124 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_125 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 759, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))

private theorem fok_BN_125 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_125 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_126 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk (.split 2 ⟨false, 161, 256⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))

private theorem fok_BN_126 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_126 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_127 : FiniteInitTree4 := .split 2 ⟨false, 391, 640⟩ ft_BN_125 ft_BN_126

private theorem fok_BN_127 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_127 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_125 fok_BN_126

@[expose] def ft_BN_128 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 8000000⟩ ft_BN_124 ft_BN_127

private theorem fok_BN_128 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_128 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_124 fok_BN_127

@[expose] def ft_BN_129 : FiniteInitTree4 := .split 3 ⟨false, 1902173, 4000000⟩ ft_BN_123 ft_BN_128

private theorem fok_BN_129 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_129 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_123 fok_BN_128

@[expose] def ft_BN_130 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_118 ft_BN_129

private theorem fok_BN_130 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_130 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_118 fok_BN_129

@[expose] def ft_BN_131 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1902173, 4000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty (.split 2 ⟨false, 437, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty))) .leafEmpty))))

private theorem fok_BN_131 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_131 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_132 : FiniteInitTree4 := .split 2 ⟨false, 207, 320⟩ ft_BN_130 ft_BN_131

private theorem fok_BN_132 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_132 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 207, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 207, 320⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_130 fok_BN_131

@[expose] def ft_BN_133 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ ft_BN_117 ft_BN_132

private theorem fok_BN_133 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_133 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_117 fok_BN_132

@[expose] def ft_BN_134 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨false, 207, 320⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem fok_BN_134 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_134 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_135 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ ft_BN_133 ft_BN_134

private theorem fok_BN_135 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_135 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_133 fok_BN_134

@[expose] def ft_BN_136 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_BN_136 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_136 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_137 : FiniteInitTree4 := .split 2 ⟨false, 23, 32⟩ ft_BN_135 ft_BN_136

private theorem fok_BN_137 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_137 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 32⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_135 fok_BN_136

@[expose] def ft_BN_138 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ ft_BN_116 ft_BN_137

private theorem fok_BN_138 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_138 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_116 fok_BN_137

@[expose] def ft_BN_139 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ ft_BN_115 ft_BN_138

private theorem fok_BN_139 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_139 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_115 fok_BN_138

@[expose] def ft_BN_140 : FiniteInitTree4 :=
  .leafEmpty

private theorem fok_BN_140 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 80⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_140 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_141 : FiniteInitTree4 := .split 2 ⟨false, 69, 80⟩ ft_BN_139 ft_BN_140

private theorem fok_BN_141 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_141 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 69, 80⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_139 fok_BN_140

@[expose] def ft_BN_142 : FiniteInitTree4 := .split 2 ⟨false, 23, 40⟩ ft_BN_104 ft_BN_141

private theorem fok_BN_142 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_142 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_104 fok_BN_141

@[expose] def ft_BN_143 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ ft_BN_45 ft_BN_142

private theorem fok_BN_143 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_143 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_45 fok_BN_142

@[expose] def ft_BN_144 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ ft_BN_38 ft_BN_143

private theorem fok_BN_144 :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_144 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_38 fok_BN_143

theorem fok_BN_root :
    checkInitExportTree15To19 13 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1346536997018901302⟩, ⟨false, 1346536997018901303⟩⟩) (some ⟨false, 1471841994045935361⟩) hcS_BN ⟨false, 1346535117756848793⟩ ⟨false, 1471839941845657160⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 23, 20⟩, gu := ⟨false, 23, 20⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_144 = true :=
  fok_BN_144

end BerryEsseen.Data.Finite12To14.Floor13

end
