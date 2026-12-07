module

public import BerryEsseen.Certificates.CompactGridPieces
public import BerryEsseen.Certificates.PrawitzQuadrature

@[expose] public section
namespace BerryEsseen

private theorem piece18360_0 : CompactPieceBound false 18360 18394 18360000 24771761 ⟨false,1911388360151983⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18360_1 : CompactPieceBound false 18360 18394 24771761 33422690 ⟨false,2570656726489173⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18360_2 : CompactPieceBound false 18360 18394 33422690 45094756 ⟨false,3451461734522634⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18360_3 : CompactPieceBound false 18360 18394 45094756 60843032 ⟨false,4621345391168487⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18360_4 : CompactPieceBound false 18360 18394 60843032 82091036 ⟨false,6159726637884995⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18360_5 : CompactPieceBound false 18360 18394 82091036 110759433 ⟨false,8147912232157064⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18360_6 : CompactPieceBound false 18360 18394 110759433 149439614 ⟨false,10639238348939494⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18360_7 : CompactPieceBound false 18360 18394 149439614 201627986 ⟨false,13587237536300060⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18360_8 : CompactPieceBound false 18360 18394 201627986 272041972 ⟨false,16699741177418105⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18360_9 : CompactPieceBound false 18360 18394 272041972 367046460 ⟨false,19185683147691856⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18360_10 : CompactPieceBound false 18360 18394 367046460 495229129 ⟨false,19425025551796715⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18360_11 : CompactPieceBound false 18360 18394 495229129 668176713 ⟨false,15698243258095344⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18360_12 : CompactPieceBound false 18360 18394 668176713 895808000 ⟨false,8543478574592051⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 94) (by prawitz_kernel_rfl)

private theorem piece18360_13 : CompactPieceBound true 18360 18394 894720000 1079040939 ⟨false,1609753086867331⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18360_14 : CompactPieceBound true 18360 18394 1079040939 1301333772 ⟨false,486941668681890⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18360_15 : CompactPieceBound true 18360 18394 1301333772 1569421088 ⟨false,123899853724006⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18360_16 : CompactPieceBound true 18360 18394 1569421088 1892736985 ⟨false,32314586268728⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18360_17 : CompactPieceBound true 18360 18394 1892736985 2282659095 ⟨false,14858096480979⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18360_18 : CompactPieceBound true 18360 18394 2282659095 2752908936 ⟨false,50185733743468⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18360_19 : CompactPieceBound true 18360 18394 2752908936 3320034796 ⟨false,1228675604548259⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18360_20 : CompactPieceBound true 18360 18394 3320034796 3840000000 ⟨false,4349098325237570⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 75) (by prawitz_kernel_rfl)

private theorem compactPiecesRow18360 : CompactCapOn 18360 18394 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece18360_0 (CompactPieceBound.join piece18360_1 piece18360_2)) (CompactPieceBound.join piece18360_3 (CompactPieceBound.join piece18360_4 piece18360_5))) (CompactPieceBound.join (CompactPieceBound.join piece18360_6 (CompactPieceBound.join piece18360_7 piece18360_8)) (CompactPieceBound.join (CompactPieceBound.join piece18360_9 piece18360_10) (CompactPieceBound.join piece18360_11 piece18360_12))))
    (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece18360_13 piece18360_14) (CompactPieceBound.join piece18360_15 piece18360_16)) (CompactPieceBound.join (CompactPieceBound.join piece18360_17 piece18360_18) (CompactPieceBound.join piece18360_19 piece18360_20))) (by prawitz_kernel_rfl)

private theorem piece18394_0 : CompactPieceBound false 18394 18428 18394000 24817636 ⟨false,1914908473425308⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18394_1 : CompactPieceBound false 18394 18428 24817636 33484579 ⟨false,2575379229490398⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18394_2 : CompactPieceBound false 18394 18428 33484579 45178266 ⟨false,3457789688078272⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18394_3 : CompactPieceBound false 18394 18428 45178266 60955703 ⟨false,4629784519506146⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18394_4 : CompactPieceBound false 18394 18428 60955703 82243052 ⟨false,6170920296573506⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18394_5 : CompactPieceBound false 18394 18428 82243052 110964528 ⟨false,8162620205566733⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18394_6 : CompactPieceBound false 18394 18428 110964528 149716340 ⟨false,10658281134781373⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18394_7 : CompactPieceBound false 18394 18428 149716340 202001343 ⟨false,13611284636588927⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18394_8 : CompactPieceBound false 18394 18428 202001343 272545720 ⟨false,16728938612757125⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18394_9 : CompactPieceBound false 18394 18428 272545720 367726127 ⟨false,19218796740904224⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18394_10 : CompactPieceBound false 18394 18428 367726127 496146158 ⟨false,19458575521755536⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18394_11 : CompactPieceBound false 18394 18428 496146158 669413994 ⟨false,15727023439407165⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18394_12 : CompactPieceBound false 18394 18428 669413994 896896000 ⟨false,8551577683899872⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 94) (by prawitz_kernel_rfl)

private theorem piece18394_13 : CompactPieceBound true 18394 18428 895808000 1080353080 ⟨false,1620638097471756⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18394_14 : CompactPieceBound true 18394 18428 1080353080 1302916228 ⟨false,491675688256202⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18394_15 : CompactPieceBound true 18394 18428 1302916228 1571329543 ⟨false,125637796304336⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18394_16 : CompactPieceBound true 18394 18428 1571329543 1895038608 ⟨false,32975104036799⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18394_17 : CompactPieceBound true 18394 18428 1895038608 2285434877 ⟨false,15308884238501⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18394_18 : CompactPieceBound true 18394 18428 2285434877 2756256551 ⟨false,52325083848161⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18394_19 : CompactPieceBound true 18394 18428 2756256551 3324072053 ⟨false,1267040996773620⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18394_20 : CompactPieceBound true 18394 18428 3324072053 3840000000 ⟨false,4335858413439209⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 74) (by prawitz_kernel_rfl)

private theorem compactPiecesRow18394 : CompactCapOn 18394 18428 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece18394_0 (CompactPieceBound.join piece18394_1 piece18394_2)) (CompactPieceBound.join piece18394_3 (CompactPieceBound.join piece18394_4 piece18394_5))) (CompactPieceBound.join (CompactPieceBound.join piece18394_6 (CompactPieceBound.join piece18394_7 piece18394_8)) (CompactPieceBound.join (CompactPieceBound.join piece18394_9 piece18394_10) (CompactPieceBound.join piece18394_11 piece18394_12))))
    (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece18394_13 piece18394_14) (CompactPieceBound.join piece18394_15 piece18394_16)) (CompactPieceBound.join (CompactPieceBound.join piece18394_17 piece18394_18) (CompactPieceBound.join piece18394_19 piece18394_20))) (by prawitz_kernel_rfl)

private theorem piece18428_0 : CompactPieceBound false 18428 18462 18428000 24863516 ⟨false,1918430002117799⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18428_1 : CompactPieceBound false 18428 18462 24863516 33546485 ⟨false,2580105153180862⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18428_2 : CompactPieceBound false 18428 18462 33546485 45261788 ⟨false,3464115898338268⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18428_3 : CompactPieceBound false 18428 18462 45261788 61068396 ⟨false,4638226105801792⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18428_4 : CompactPieceBound false 18428 18462 61068396 82395106 ⟨false,6182117696473776⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18428_5 : CompactPieceBound false 18428 18462 82395106 111169690 ⟨false,8177334708288636⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18428_6 : CompactPieceBound false 18428 18462 111169690 149993144 ⟨false,10677323833077668⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18428_7 : CompactPieceBound false 18428 18462 149993144 202374826 ⟨false,13635338685286536⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18428_8 : CompactPieceBound false 18428 18462 202374826 273049625 ⟨false,16758134096677803⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18428_9 : CompactPieceBound false 18428 18462 273049625 368406011 ⟨false,19251908205833904⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18428_10 : CompactPieceBound false 18428 18462 368406011 497063480 ⟨false,19492118607513861⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18428_11 : CompactPieceBound false 18428 18462 497063480 670651671 ⟨false,15755798668126438⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18428_12 : CompactPieceBound false 18428 18462 670651671 897984000 ⟨false,8559708592071242⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 94) (by prawitz_kernel_rfl)

private theorem piece18428_13 : CompactPieceBound true 18428 18462 896896000 1081665217 ⟨false,1631555688646894⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18428_14 : CompactPieceBound true 18428 18462 1081665217 1304498679 ⟨false,496438408329341⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18428_15 : CompactPieceBound true 18428 18462 1304498679 1573237990 ⟨false,127393998869924⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18428_16 : CompactPieceBound true 18428 18462 1573237990 1897340205 ⟨false,33646926125598⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18428_17 : CompactPieceBound true 18428 18462 1897340205 2288210617 ⟨false,15773585409374⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18428_18 : CompactPieceBound true 18428 18462 2288210617 2759604124 ⟨false,54543952283321⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18428_19 : CompactPieceBound true 18428 18462 2759604124 3328109258 ⟨false,1306188933991488⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18428_20 : CompactPieceBound true 18428 18462 3328109258 3840000000 ⟨false,4321068712672464⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 74) (by prawitz_kernel_rfl)

private theorem compactPiecesRow18428 : CompactCapOn 18428 18462 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece18428_0 (CompactPieceBound.join piece18428_1 piece18428_2)) (CompactPieceBound.join piece18428_3 (CompactPieceBound.join piece18428_4 piece18428_5))) (CompactPieceBound.join (CompactPieceBound.join piece18428_6 (CompactPieceBound.join piece18428_7 piece18428_8)) (CompactPieceBound.join (CompactPieceBound.join piece18428_9 piece18428_10) (CompactPieceBound.join piece18428_11 piece18428_12))))
    (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece18428_13 piece18428_14) (CompactPieceBound.join piece18428_15 piece18428_16)) (CompactPieceBound.join (CompactPieceBound.join piece18428_17 piece18428_18) (CompactPieceBound.join piece18428_19 piece18428_20))) (by prawitz_kernel_rfl)

theorem compactPrawitzRows17 : CompactCapOn 18360 18462 :=
  (CompactCapOn.join compactPiecesRow18360 (CompactCapOn.join compactPiecesRow18394 compactPiecesRow18428))

end BerryEsseen
