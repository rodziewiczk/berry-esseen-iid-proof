module

public import BerryEsseen.Certificates.CompactGridPieces
public import BerryEsseen.Certificates.PrawitzQuadrature

@[expose] public section
namespace BerryEsseen

private theorem piece16241_0 : CompactPieceBound false 16241 16362 16241000 23613201 ⟨false,2198403022797147⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16241_1 : CompactPieceBound false 16241 16362 23613201 34331857 ⟨false,3183057022492345⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16241_2 : CompactPieceBound false 16241 16362 34331857 49916018 ⟨false,4594652301097534⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16241_3 : CompactPieceBound false 16241 16362 49916018 72574286 ⟨false,6594385779967042⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16241_4 : CompactPieceBound false 16241 16362 72574286 105517799 ⟨false,9361090075131716⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16241_5 : CompactPieceBound false 16241 16362 105517799 153415321 ⟨false,13006038792101590⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16241_6 : CompactPieceBound false 16241 16362 153415321 223054921 ⟨false,17314615715597024⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16241_7 : CompactPieceBound false 16241 16362 223054921 324305935 ⟨false,21137568000853580⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16241_8 : CompactPieceBound false 16241 16362 324305935 471517715 ⟨false,21402307106951351⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16241_9 : CompactPieceBound false 16241 16362 471517715 685553174 ⟨false,14695701940012493⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16241_10 : CompactPieceBound false 16241 16362 685553174 830784000 ⟨false,3486191950085818⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 50) (by prawitz_kernel_rfl)

private theorem piece16241_11 : CompactPieceBound true 16241 16362 826912000 1115692373 ⟨false,1253419567094630⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16241_12 : CompactPieceBound true 16241 16362 1115692373 1505322800 ⟨false,114897412540883⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16241_13 : CompactPieceBound true 16241 16362 1505322800 2031022899 ⟨false,7559764760549⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16241_14 : CompactPieceBound true 16241 16362 2031022899 2740311940 ⟨false,9257925331057⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16241_15 : CompactPieceBound true 16241 16362 2740311940 3697304240 ⟨false,3549674119663936⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16241_16 : CompactPieceBound true 16241 16362 3697304240 3840000000 ⟨false,707815539117933⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 13) (by prawitz_kernel_rfl)

private theorem compactPiecesRow16241 : CompactCapOn 16241 16362 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece16241_0 piece16241_1) (CompactPieceBound.join piece16241_2 (CompactPieceBound.join piece16241_3 piece16241_4))) (CompactPieceBound.join (CompactPieceBound.join piece16241_5 (CompactPieceBound.join piece16241_6 piece16241_7)) (CompactPieceBound.join piece16241_8 (CompactPieceBound.join piece16241_9 piece16241_10))))
    (CompactPieceBound.join (CompactPieceBound.join piece16241_11 (CompactPieceBound.join piece16241_12 piece16241_13)) (CompactPieceBound.join piece16241_14 (CompactPieceBound.join piece16241_15 piece16241_16))) (by prawitz_kernel_rfl)

private theorem piece16362_0 : CompactPieceBound false 16362 16484 16362000 23789127 ⟨false,2214696937787132⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16362_1 : CompactPieceBound false 16362 16484 23789127 34587642 ⟨false,3206593759393011⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16362_2 : CompactPieceBound false 16362 16484 34587642 50287914 ⟨false,4628513197255551⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16362_3 : CompactPieceBound false 16362 16484 50287914 73115003 ⟨false,6642754806066925⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16362_4 : CompactPieceBound false 16362 16484 73115003 106303964 ⟨false,9429311986060145⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16362_5 : CompactPieceBound false 16362 16484 106303964 154558345 ⟨false,13100101673469014⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16362_6 : CompactPieceBound false 16362 16484 154558345 224716791 ⟨false,17439184241621458⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16362_7 : CompactPieceBound false 16362 16484 224716791 326722180 ⟨false,21291885431924964⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16362_8 : CompactPieceBound false 16362 16484 326722180 475030761 ⟨false,21569511869659101⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16362_9 : CompactPieceBound false 16362 16484 475030761 690660889 ⟨false,14835129011303612⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16362_10 : CompactPieceBound false 16362 16484 690660889 834688000 ⟨false,3498674419808640⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 49) (by prawitz_kernel_rfl)

private theorem piece16362_11 : CompactPieceBound true 16362 16484 830784000 1055817129 ⟨false,1201111578504353⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16362_12 : CompactPieceBound true 16362 16484 1055817129 1341804640 ⟨false,193176487867010⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16362_13 : CompactPieceBound true 16362 16484 1341804640 1705257154 ⟨false,22073503150133⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16362_14 : CompactPieceBound true 16362 16484 1705257154 2167157492 ⟨false,3338735265985⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16362_15 : CompactPieceBound true 16362 16484 2167157492 2754172065 ⟨false,10667789811336⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16362_16 : CompactPieceBound true 16362 16484 2754172065 3500190383 ⟨false,1754272281821346⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16362_17 : CompactPieceBound true 16362 16484 3500190383 3840000000 ⟨false,2528217823762244⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 38) (by prawitz_kernel_rfl)

private theorem compactPiecesRow16362 : CompactCapOn 16362 16484 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece16362_0 piece16362_1) (CompactPieceBound.join piece16362_2 (CompactPieceBound.join piece16362_3 piece16362_4))) (CompactPieceBound.join (CompactPieceBound.join piece16362_5 (CompactPieceBound.join piece16362_6 piece16362_7)) (CompactPieceBound.join piece16362_8 (CompactPieceBound.join piece16362_9 piece16362_10))))
    (CompactPieceBound.join (CompactPieceBound.join piece16362_11 (CompactPieceBound.join piece16362_12 piece16362_13)) (CompactPieceBound.join (CompactPieceBound.join piece16362_14 piece16362_15) (CompactPieceBound.join piece16362_16 piece16362_17))) (by prawitz_kernel_rfl)

private theorem piece16484_0 : CompactPieceBound false 16484 16607 16484000 22240610 ⟨false,1717116629311233⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16484_1 : CompactPieceBound false 16484 16607 22240610 30007590 ⟨false,2309893101021906⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16484_2 : CompactPieceBound false 16484 16607 30007590 40487002 ⟨false,3102314869102471⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16484_3 : CompactPieceBound false 16484 16607 40487002 54626123 ⟨false,4155675399680657⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16484_4 : CompactPieceBound false 16484 16607 54626123 73703019 ⟨false,5542480687953379⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16484_5 : CompactPieceBound false 16484 16607 73703019 99442082 ⟨false,7337911768736878⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16484_6 : CompactPieceBound false 16484 16607 99442082 134169932 ⟨false,9593608573025160⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16484_7 : CompactPieceBound false 16484 16607 134169932 181025713 ⟨false,12273286515053879⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16484_8 : CompactPieceBound false 16484 16607 181025713 244244825 ⟨false,15118792369413622⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16484_9 : CompactPieceBound false 16484 16607 244244825 329541784 ⟨false,17411765585385300⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16484_10 : CompactPieceBound false 16484 16607 329541784 444626792 ⟨false,17660917993546316⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16484_11 : CompactPieceBound false 16484 16607 444626792 599902652 ⟨false,14231475451580206⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16484_12 : CompactPieceBound false 16484 16607 599902652 809405114 ⟨false,7690174132071976⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16484_13 : CompactPieceBound false 16484 16607 809405114 838624000 ⟨false,480930255145416⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 12) (by prawitz_kernel_rfl)

private theorem piece16484_14 : CompactPieceBound true 16484 16607 834688000 1060778604 ⟨false,1239228093041660⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16484_15 : CompactPieceBound true 16484 16607 1060778604 1348110025 ⟨false,202860815022115⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16484_16 : CompactPieceBound true 16484 16607 1348110025 1713270461 ⟨false,23844018337421⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16484_17 : CompactPieceBound true 16484 16607 1713270461 2177341348 ⟨false,3786584130545⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16484_18 : CompactPieceBound true 16484 16607 2177341348 2767114407 ⟨false,13092359280714⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16484_19 : CompactPieceBound true 16484 16607 2767114407 3516638389 ⟨false,1957126774557646⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16484_20 : CompactPieceBound true 16484 16607 3516638389 3840000000 ⟨false,2404775680690477⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 36) (by prawitz_kernel_rfl)

private theorem compactPiecesRow16484 : CompactCapOn 16484 16607 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece16484_0 (CompactPieceBound.join piece16484_1 piece16484_2)) (CompactPieceBound.join (CompactPieceBound.join piece16484_3 piece16484_4) (CompactPieceBound.join piece16484_5 piece16484_6))) (CompactPieceBound.join (CompactPieceBound.join piece16484_7 (CompactPieceBound.join piece16484_8 piece16484_9)) (CompactPieceBound.join (CompactPieceBound.join piece16484_10 piece16484_11) (CompactPieceBound.join piece16484_12 piece16484_13))))
    (CompactPieceBound.join (CompactPieceBound.join piece16484_14 (CompactPieceBound.join piece16484_15 piece16484_16)) (CompactPieceBound.join (CompactPieceBound.join piece16484_17 piece16484_18) (CompactPieceBound.join piece16484_19 piece16484_20))) (by prawitz_kernel_rfl)

private theorem piece16607_0 : CompactPieceBound false 16607 16731 16607000 21105259 ⟨false,1342074696504439⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_1 : CompactPieceBound false 16607 16731 21105259 26821952 ⟨false,1701880045524597⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_2 : CompactPieceBound false 16607 16731 26821952 34087117 ⟨false,2156247071002218⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_3 : CompactPieceBound false 16607 16731 34087117 43320187 ⟨false,2728382193797737⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_4 : CompactPieceBound false 16607 16731 43320187 55054203 ⟨false,3445673889231031⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_5 : CompactPieceBound false 16607 16731 55054203 69966604 ⟨false,4338938670827567⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_6 : CompactPieceBound false 16607 16731 69966604 88918298 ⟨false,5439747486287352⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_7 : CompactPieceBound false 16607 16731 88918298 113003411 ⟨false,6773963671455183⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_8 : CompactPieceBound false 16607 16731 113003411 143612420 ⟨false,8348018216171433⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_9 : CompactPieceBound false 16607 16731 143612420 182512440 ⟨false,10122753991765609⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_10 : CompactPieceBound false 16607 16731 182512440 231949251 ⟨false,11968821747644186⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_11 : CompactPieceBound false 16607 16731 231949251 294776927 ⟨false,13601853064825677⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_12 : CompactPieceBound false 16607 16731 294776927 374622648 ⟨false,14461559415249601⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_13 : CompactPieceBound false 16607 16731 374622648 476096057 ⟨false,13791227587055424⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_14 : CompactPieceBound false 16607 16731 476096057 605055409 ⟨false,11040049221858546⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_15 : CompactPieceBound false 16607 16731 605055409 768945791 ⟨false,6728502999140158⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_16 : CompactPieceBound false 16607 16731 768945791 842592000 ⟨false,1436160692551918⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 37) (by prawitz_kernel_rfl)

private theorem piece16607_17 : CompactPieceBound true 16607 16731 838624000 1065780744 ⟨false,1278260090009826⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_18 : CompactPieceBound true 16607 16731 1065780744 1354467086 ⟨false,212960663998768⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_19 : CompactPieceBound true 16607 16731 1354467086 1721349457 ⟨false,25745175138982⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_20 : CompactPieceBound true 16607 16731 1721349457 2187608690 ⟨false,4292380778310⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_21 : CompactPieceBound true 16607 16731 2187608690 2780162849 ⟨false,16026027185134⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_22 : CompactPieceBound true 16607 16731 2780162849 3533221245 ⟨false,2172207720191857⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16607_23 : CompactPieceBound true 16607 16731 3533221245 3840000000 ⟨false,2270371602005769⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 34) (by prawitz_kernel_rfl)

private theorem compactPiecesRow16607 : CompactCapOn 16607 16731 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece16607_0 piece16607_1) (CompactPieceBound.join piece16607_2 piece16607_3)) (CompactPieceBound.join (CompactPieceBound.join piece16607_4 piece16607_5) (CompactPieceBound.join piece16607_6 piece16607_7))) (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece16607_8 piece16607_9) (CompactPieceBound.join piece16607_10 piece16607_11)) (CompactPieceBound.join (CompactPieceBound.join piece16607_12 piece16607_13) (CompactPieceBound.join piece16607_14 (CompactPieceBound.join piece16607_15 piece16607_16)))))
    (CompactPieceBound.join (CompactPieceBound.join piece16607_17 (CompactPieceBound.join piece16607_18 piece16607_19)) (CompactPieceBound.join (CompactPieceBound.join piece16607_20 piece16607_21) (CompactPieceBound.join piece16607_22 piece16607_23))) (by prawitz_kernel_rfl)

theorem compactPrawitzRows08 : CompactCapOn 16241 16731 :=
  (CompactCapOn.join (CompactCapOn.join compactPiecesRow16241 compactPiecesRow16362) (CompactCapOn.join compactPiecesRow16484 compactPiecesRow16607))

end BerryEsseen
