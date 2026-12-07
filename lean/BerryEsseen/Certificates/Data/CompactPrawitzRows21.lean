module

public import BerryEsseen.Certificates.CompactGridPieces
public import BerryEsseen.Certificates.PrawitzQuadrature

@[expose] public section
namespace BerryEsseen

private theorem piece18877_0 : CompactPieceBound false 18877 18947 18877000 25469316 ⟨false,1964922577061782⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18877_1 : CompactPieceBound false 18877 18947 25469316 34363851 ⟨false,2642530856587017⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18877_2 : CompactPieceBound false 18877 18947 34363851 46364596 ⟨false,3547752414753063⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18877_3 : CompactPieceBound false 18877 18947 46364596 62556331 ⟨false,4749928228493628⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18877_4 : CompactPieceBound false 18877 18947 62556331 84402665 ⟨false,6330579346350495⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18877_5 : CompactPieceBound false 18877 18947 84402665 113878348 ⟨false,8373169669354168⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18877_6 : CompactPieceBound false 18877 18947 113878348 153647747 ⟨false,10932590046232998⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18877_7 : CompactPieceBound false 18877 18947 153647747 207305720 ⟨false,13961843440924226⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18877_8 : CompactPieceBound false 18877 18947 207305720 279702524 ⟨false,17163470395458987⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18877_9 : CompactPieceBound false 18877 18947 279702524 377382288 ⟨false,19730326736568607⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18877_10 : CompactPieceBound false 18877 18947 377382288 509174515 ⟨false,20008355333115509⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18877_11 : CompactPieceBound false 18877 18947 509174515 686992215 ⟨false,16233685685945750⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18877_12 : CompactPieceBound false 18877 18947 686992215 913504000 ⟨false,8763994971031975⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 92) (by prawitz_kernel_rfl)

private theorem piece18877_13 : CompactPieceBound true 18877 18947 911264000 1158096632 ⟨false,2020261061017049⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18877_14 : CompactPieceBound true 18877 18947 1158096632 1471788439 ⟨false,438003062081741⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18877_15 : CompactPieceBound true 18877 18947 1471788439 1870449461 ⟨false,81188251906568⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18877_16 : CompactPieceBound true 18877 18947 1870449461 2377095183 ⟨false,28857485746160⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18877_17 : CompactPieceBound true 18877 18947 2377095183 3020975261 ⟨false,261568129680273⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18877_18 : CompactPieceBound true 18877 18947 3020975261 3839262145 ⟨false,5169832858043107⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18877_19 : CompactPieceBound true 18877 18947 3839262145 3840000000 ⟨false,40187579430⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 1) (by prawitz_kernel_rfl)

private theorem compactPiecesRow18877 : CompactCapOn 18877 18947 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece18877_0 (CompactPieceBound.join piece18877_1 piece18877_2)) (CompactPieceBound.join piece18877_3 (CompactPieceBound.join piece18877_4 piece18877_5))) (CompactPieceBound.join (CompactPieceBound.join piece18877_6 (CompactPieceBound.join piece18877_7 piece18877_8)) (CompactPieceBound.join (CompactPieceBound.join piece18877_9 piece18877_10) (CompactPieceBound.join piece18877_11 piece18877_12))))
    (CompactPieceBound.join (CompactPieceBound.join piece18877_13 (CompactPieceBound.join piece18877_14 piece18877_15)) (CompactPieceBound.join (CompactPieceBound.join piece18877_16 piece18877_17) (CompactPieceBound.join piece18877_18 piece18877_19))) (by prawitz_kernel_rfl)

private theorem piece18947_0 : CompactPieceBound false 18947 19018 18947000 27547537 ⟨false,2562431687201496⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18947_1 : CompactPieceBound false 18947 19018 27547537 40052104 ⟨false,3708600583198878⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18947_2 : CompactPieceBound false 18947 19018 40052104 58232855 ⟨false,5349987707196478⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18947_3 : CompactPieceBound false 18947 19018 58232855 84666378 ⟨false,7671493692520987⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18947_4 : CompactPieceBound false 18947 19018 84666378 123098841 ⟨false,10875474250954107⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18947_5 : CompactPieceBound false 18947 19018 123098841 178976905 ⟨false,15080817397395140⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18947_6 : CompactPieceBound false 18947 19018 178976905 260219638 ⟨false,20026102463931393⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18947_7 : CompactPieceBound false 18947 19018 260219638 378340790 ⟨false,24393783966357311⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18947_8 : CompactPieceBound false 18947 19018 378340790 550080553 ⟨false,24725990853620051⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18947_9 : CompactPieceBound false 18947 19018 550080553 799777961 ⟨false,17269721051633181⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18947_10 : CompactPieceBound false 18947 19018 799777961 915776000 ⟨false,3338140370104515⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 35) (by prawitz_kernel_rfl)

private theorem piece18947_11 : CompactPieceBound true 18947 19018 913504000 1160943377 ⟨false,2043797690873068⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18947_12 : CompactPieceBound true 18947 19018 1160943377 1475406276 ⟨false,445669095562952⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18947_13 : CompactPieceBound true 18947 19018 1475406276 1875047259 ⟨false,83304999916239⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18947_14 : CompactPieceBound true 18947 19018 1875047259 2382938380 ⟨false,29972950598293⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18947_15 : CompactPieceBound true 18947 19018 2382938380 3028401191 ⟨false,272373500881296⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18947_16 : CompactPieceBound true 18947 19018 3028401191 3840000000 ⟨false,5092509715272705⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem compactPiecesRow18947 : CompactCapOn 18947 19018 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece18947_0 piece18947_1) (CompactPieceBound.join piece18947_2 (CompactPieceBound.join piece18947_3 piece18947_4))) (CompactPieceBound.join (CompactPieceBound.join piece18947_5 (CompactPieceBound.join piece18947_6 piece18947_7)) (CompactPieceBound.join piece18947_8 (CompactPieceBound.join piece18947_9 piece18947_10))))
    (CompactPieceBound.join (CompactPieceBound.join piece18947_11 (CompactPieceBound.join piece18947_12 piece18947_13)) (CompactPieceBound.join piece18947_14 (CompactPieceBound.join piece18947_15 piece18947_16))) (by prawitz_kernel_rfl)

private theorem piece19018_0 : CompactPieceBound false 19018 19089 19018000 27650760 ⟨false,2571973781470301⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19018_1 : CompactPieceBound false 19018 19089 27650760 40202177 ⟨false,3722372397594642⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19018_2 : CompactPieceBound false 19018 19089 40202177 58451045 ⟨false,5369774191159252⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19018_3 : CompactPieceBound false 19018 19089 58451045 84983605 ⟨false,7699697872786165⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19018_4 : CompactPieceBound false 19018 19089 84983605 123560063 ⟨false,10915114542239073⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19018_5 : CompactPieceBound false 19018 19089 123560063 179647487 ⟨false,15135112849206074⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19018_6 : CompactPieceBound false 19018 19089 179647487 261194608 ⟨false,20097030576200713⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19018_7 : CompactPieceBound false 19018 19089 261194608 379758337 ⟨false,24478551830260305⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19018_8 : CompactPieceBound false 19018 19089 379758337 552141567 ⟨false,24811198032550351⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19018_9 : CompactPieceBound false 19018 19089 552141567 802774525 ⟨false,17333232068892170⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19018_10 : CompactPieceBound false 19018 19089 802774525 918048000 ⟨false,3328223748867358⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 35) (by prawitz_kernel_rfl)

private theorem piece19018_11 : CompactPieceBound true 19018 19089 915776000 1235590132 ⟨false,2264147447662375⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19018_12 : CompactPieceBound true 19018 19089 1235590132 1667092157 ⟨false,323500912670935⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19018_13 : CompactPieceBound true 19018 19089 1667092157 2249286572 ⟨false,50198302682829⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19018_14 : CompactPieceBound true 19018 19089 2249286572 3034799300 ⟨false,293880660069782⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19018_15 : CompactPieceBound true 19018 19089 3034799300 3840000000 ⟨false,5071712238900334⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 76) (by prawitz_kernel_rfl)

private theorem compactPiecesRow19018 : CompactCapOn 19018 19089 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece19018_0 piece19018_1) (CompactPieceBound.join piece19018_2 (CompactPieceBound.join piece19018_3 piece19018_4))) (CompactPieceBound.join (CompactPieceBound.join piece19018_5 (CompactPieceBound.join piece19018_6 piece19018_7)) (CompactPieceBound.join piece19018_8 (CompactPieceBound.join piece19018_9 piece19018_10))))
    (CompactPieceBound.join (CompactPieceBound.join piece19018_11 piece19018_12) (CompactPieceBound.join piece19018_13 (CompactPieceBound.join piece19018_14 piece19018_15))) (by prawitz_kernel_rfl)

private theorem piece19089_0 : CompactPieceBound false 19089 19160 19089000 30812314 ⟨false,3490499531031301⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19089_1 : CompactPieceBound false 19089 19160 30812314 49735406 ⟨false,5595006910635737⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19089_2 : CompactPieceBound false 19089 19160 49735406 80279979 ⟨false,8904249497972010⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19089_3 : CompactPieceBound false 19089 19160 80279979 129583279 ⟨false,13944888947231172⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19089_4 : CompactPieceBound false 19089 19160 129583279 209165843 ⟨false,21041064934196821⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19089_5 : CompactPieceBound false 19089 19160 209165843 337623458 ⟨false,29077222557593397⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19089_6 : CompactPieceBound false 19089 19160 337623458 544972383 ⟨false,32232018123032084⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19089_7 : CompactPieceBound false 19089 19160 544972383 879663141 ⟨false,20856631524930544⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19089_8 : CompactPieceBound false 19089 19160 879663141 920320000 ⟨false,971710223599272⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 10) (by prawitz_kernel_rfl)

private theorem piece19089_9 : CompactPieceBound true 19089 19160 918048000 1166718201 ⟨false,2090197368436318⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19089_10 : CompactPieceBound true 19089 19160 1166718201 1482745320 ⟨false,460955150023028⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19089_11 : CompactPieceBound true 19089 19160 1482745320 1884374218 ⟨false,87597966165824⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19089_12 : CompactPieceBound true 19089 19160 1884374218 2394791712 ⟨false,32294876006232⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19089_13 : CompactPieceBound true 19089 19160 2394791712 3043465215 ⟨false,295058303742195⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19089_14 : CompactPieceBound true 19089 19160 3043465215 3840000000 ⟨false,4937988457217366⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 94) (by prawitz_kernel_rfl)

private theorem compactPiecesRow19089 : CompactCapOn 19089 19160 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece19089_0 piece19089_1) (CompactPieceBound.join piece19089_2 piece19089_3)) (CompactPieceBound.join (CompactPieceBound.join piece19089_4 piece19089_5) (CompactPieceBound.join piece19089_6 (CompactPieceBound.join piece19089_7 piece19089_8))))
    (CompactPieceBound.join (CompactPieceBound.join piece19089_9 (CompactPieceBound.join piece19089_10 piece19089_11)) (CompactPieceBound.join piece19089_12 (CompactPieceBound.join piece19089_13 piece19089_14))) (by prawitz_kernel_rfl)

private theorem piece19160_0 : CompactPieceBound false 19160 19231 19160000 30926920 ⟨false,3503398109046692⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19160_1 : CompactPieceBound false 19160 19231 30926920 49920399 ⟨false,5615598989979318⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19160_2 : CompactPieceBound false 19160 19231 49920399 80578586 ⟨false,8936806179306940⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19160_3 : CompactPieceBound false 19160 19231 80578586 130065278 ⟨false,13995338434346947⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19160_4 : CompactPieceBound false 19160 19231 130065278 209943861 ⟨false,21115934660614135⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19160_5 : CompactPieceBound false 19160 19231 209943861 338879290 ⟨false,29178402013831429⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19160_6 : CompactPieceBound false 19160 19231 338879290 546999480 ⟨false,32342260357834209⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19160_7 : CompactPieceBound false 19160 19231 546999480 882935159 ⟨false,20934087975839336⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19160_8 : CompactPieceBound false 19160 19231 882935159 922592000 ⟨false,951044214688830⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 9) (by prawitz_kernel_rfl)

private theorem piece19160_9 : CompactPieceBound true 19160 19231 920320000 1241721020 ⟨false,2316653664759493⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19160_10 : CompactPieceBound true 19160 19231 1241721020 1675364124 ⟨false,335997256874350⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19160_11 : CompactPieceBound true 19160 19231 1675364124 2260447329 ⟨false,53462335305508⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19160_12 : CompactPieceBound true 19160 19231 2260447329 3049857696 ⟨false,318152392829070⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19160_13 : CompactPieceBound true 19160 19231 3049857696 3840000000 ⟨false,4918885626333480⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 74) (by prawitz_kernel_rfl)

private theorem compactPiecesRow19160 : CompactCapOn 19160 19231 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece19160_0 piece19160_1) (CompactPieceBound.join piece19160_2 piece19160_3)) (CompactPieceBound.join (CompactPieceBound.join piece19160_4 piece19160_5) (CompactPieceBound.join piece19160_6 (CompactPieceBound.join piece19160_7 piece19160_8))))
    (CompactPieceBound.join (CompactPieceBound.join piece19160_9 piece19160_10) (CompactPieceBound.join piece19160_11 (CompactPieceBound.join piece19160_12 piece19160_13))) (by prawitz_kernel_rfl)

theorem compactPrawitzRows21 : CompactCapOn 18877 19231 :=
  (CompactCapOn.join (CompactCapOn.join compactPiecesRow18877 compactPiecesRow18947) (CompactCapOn.join compactPiecesRow19018 (CompactCapOn.join compactPiecesRow19089 compactPiecesRow19160)))

end BerryEsseen
