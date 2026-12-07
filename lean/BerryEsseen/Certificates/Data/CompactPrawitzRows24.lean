module

public import BerryEsseen.Certificates.CompactGridPieces
public import BerryEsseen.Certificates.PrawitzQuadrature

@[expose] public section
namespace BerryEsseen

private theorem piece20489_0 : CompactPieceBound false 20489 20642 20489000 37263679 ⟨false,4988004397708717⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20489_1 : CompactPieceBound false 20489 20642 37263679 67772118 ⟨false,8971842423143845⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20489_2 : CompactPieceBound false 20489 20642 67772118 123258421 ⟨false,15878638213775406⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20489_3 : CompactPieceBound false 20489 20642 123258421 224172445 ⟨false,26868028743829589⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20489_4 : CompactPieceBound false 20489 20642 224172445 407706769 ⟨false,39937988724167032⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20489_5 : CompactPieceBound false 20489 20642 407706769 741504258 ⟨false,39922205713847702⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20489_6 : CompactPieceBound false 20489 20642 741504258 967744000 ⟨false,9676989261064878⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 43) (by prawitz_kernel_rfl)

private theorem piece20489_7 : CompactPieceBound true 20489 20642 962848000 1751150531 ⟨false,3454963380053900⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20489_8 : CompactPieceBound true 20489 20642 1751150531 3184851852 ⟨false,769014758186875⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20489_9 : CompactPieceBound true 20489 20642 3184851852 3840000000 ⟨false,3937311059253672⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 31) (by prawitz_kernel_rfl)

private theorem compactPiecesRow20489 : CompactCapOn 20489 20642 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join piece20489_0 (CompactPieceBound.join piece20489_1 piece20489_2)) (CompactPieceBound.join (CompactPieceBound.join piece20489_3 piece20489_4) (CompactPieceBound.join piece20489_5 piece20489_6)))
    (CompactPieceBound.join piece20489_7 (CompactPieceBound.join piece20489_8 piece20489_9)) (by prawitz_kernel_rfl)

private theorem check20642 : compactSlabCheck 20642 20796 128 496 200 277 = true := by
  prawitz_kernel_rfl

private theorem check20796 : compactSlabCheck 20796 20951 128 495 160 221 = true := by
  prawitz_kernel_rfl

private theorem check20951 : compactSlabCheck 20951 21108 128 495 128 176 = true := by
  prawitz_kernel_rfl

private theorem check21108 : compactSlabCheck 21108 21266 100 387 200 274 = true := by
  prawitz_kernel_rfl

private theorem check21266 : compactSlabCheck 21266 21425 100 387 160 218 = true := by
  prawitz_kernel_rfl

private theorem check21425 : compactSlabCheck 21425 21585 100 387 128 174 = true := by
  prawitz_kernel_rfl

private theorem check21585 : compactSlabCheck 21585 21746 100 386 128 174 = true := by
  prawitz_kernel_rfl

private theorem piece21746_0 : CompactPieceBound false 21746 22072 21746000 29340245 ⟨false,2261714066569251⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece21746_1 : CompactPieceBound false 21746 22072 29340245 39586612 ⟨false,3040892795541280⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece21746_2 : CompactPieceBound false 21746 22072 39586612 53411290 ⟨false,4081264167819504⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece21746_3 : CompactPieceBound false 21746 22072 53411290 72063929 ⟨false,5462091564441152⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece21746_4 : CompactPieceBound false 21746 22072 72063929 97230582 ⟨false,7276490158742071⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece21746_5 : CompactPieceBound false 21746 22072 97230582 131186121 ⟨false,9619962443353159⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece21746_6 : CompactPieceBound false 21746 22072 131186121 176999867 ⟨false,12556522282539389⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece21746_7 : CompactPieceBound false 21746 22072 176999867 238813036 ⟨false,16037962380572550⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece21746_8 : CompactPieceBound false 21746 22072 238813036 322213065 ⟨false,19741976453606432⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece21746_9 : CompactPieceBound false 21746 22072 322213065 434738679 ⟨false,22780844539610019⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece21746_10 : CompactPieceBound false 21746 22072 434738679 586561333 ⟨false,23322060647219578⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece21746_11 : CompactPieceBound false 21746 22072 586561333 791404643 ⟨false,19344157982471387⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece21746_12 : CompactPieceBound false 21746 22072 791404643 1013504000 ⟨false,9960892601327174⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 80) (by prawitz_kernel_rfl)

private theorem piece21746_13 : CompactPieceBound true 21746 22072 1003072000 1274772522 ⟨false,3256678230457633⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece21746_14 : CompactPieceBound true 21746 22072 1274772522 1620068142 ⟨false,892817832576944⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece21746_15 : CompactPieceBound true 21746 22072 1620068142 2058893454 ⟨false,231348622808804⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece21746_16 : CompactPieceBound true 21746 22072 2058893454 2616582714 ⟨false,132302597139761⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece21746_17 : CompactPieceBound true 21746 22072 2616582714 3325332406 ⟨false,1103852335912917⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece21746_18 : CompactPieceBound true 21746 22072 3325332406 3840000000 ⟨false,2696333862522354⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 58) (by prawitz_kernel_rfl)

private theorem compactPiecesRow21746 : CompactCapOn 21746 22072 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece21746_0 (CompactPieceBound.join piece21746_1 piece21746_2)) (CompactPieceBound.join piece21746_3 (CompactPieceBound.join piece21746_4 piece21746_5))) (CompactPieceBound.join (CompactPieceBound.join piece21746_6 (CompactPieceBound.join piece21746_7 piece21746_8)) (CompactPieceBound.join (CompactPieceBound.join piece21746_9 piece21746_10) (CompactPieceBound.join piece21746_11 piece21746_12))))
    (CompactPieceBound.join (CompactPieceBound.join piece21746_13 (CompactPieceBound.join piece21746_14 piece21746_15)) (CompactPieceBound.join piece21746_16 (CompactPieceBound.join piece21746_17 piece21746_18))) (by prawitz_kernel_rfl)

theorem compactPrawitzRows24 : CompactCapOn 20489 22072 :=
  (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join compactPiecesRow20489 (compactSlabCheck_sound check20642)) (CompactCapOn.join (compactSlabCheck_sound check20796) (compactSlabCheck_sound check20951))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check21108) (compactSlabCheck_sound check21266)) (CompactCapOn.join (compactSlabCheck_sound check21425) (CompactCapOn.join (compactSlabCheck_sound check21585) compactPiecesRow21746))))

end BerryEsseen
