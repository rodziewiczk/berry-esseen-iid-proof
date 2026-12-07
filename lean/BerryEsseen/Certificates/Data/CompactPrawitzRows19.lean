module

public import BerryEsseen.Certificates.CompactGridPieces
public import BerryEsseen.Certificates.PrawitzQuadrature

@[expose] public section
namespace BerryEsseen

private theorem piece18564_0 : CompactPieceBound false 18564 18598 18564000 25046999 ⟨false,1932504369941509⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18564_1 : CompactPieceBound false 18564 18598 25046999 33794044 ⟨false,2598999262326607⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18564_2 : CompactPieceBound false 18564 18598 33794044 45595801 ⟨false,3489415515116140⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18564_3 : CompactPieceBound false 18564 18598 45595801 61519054 ⟨false,4671976966499963⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18564_4 : CompactPieceBound false 18564 18598 61519054 83003143 ⟨false,6226881392503781⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18564_5 : CompactPieceBound false 18564 18598 83003143 111990072 ⟨false,8236155769995887⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18564_6 : CompactPieceBound false 18564 18598 111990072 151100031 ⟨false,10753455493686005⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18564_7 : CompactPieceBound false 18564 18598 151100031 203868273 ⟨false,13731471450252316⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18564_8 : CompactPieceBound false 18564 18598 203868273 275064632 ⟨false,16874776717806548⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18564_9 : CompactPieceBound false 18564 18598 275064632 371124721 ⟨false,19384140741756349⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18564_10 : CompactPieceBound false 18564 18598 371124721 500731635 ⟨false,19625904928290610⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18564_11 : CompactPieceBound false 18564 18598 500731635 675600851 ⟨false,15869842993030965⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18564_12 : CompactPieceBound false 18564 18598 675600851 902336000 ⟨false,8589822498948991⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 93) (by prawitz_kernel_rfl)

private theorem piece18564_13 : CompactPieceBound true 18564 18598 901248000 1145367614 ⟨false,1891814169805099⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18564_14 : CompactPieceBound true 18564 18598 1145367614 1455611529 ⟨false,397480720254565⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18564_15 : CompactPieceBound true 18564 18598 1455611529 1849890736 ⟨false,70514674730807⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18564_16 : CompactPieceBound true 18564 18598 1849890736 2350967752 ⟨false,23631021749537⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18564_17 : CompactPieceBound true 18564 18598 2350967752 2987770733 ⟨false,213569117805928⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18564_18 : CompactPieceBound true 18564 18598 2987770733 3797063551 ⟨false,5426880357671943⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18564_19 : CompactPieceBound true 18564 18598 3797063551 3840000000 ⟨false,82134511709688⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 5) (by prawitz_kernel_rfl)

private theorem compactPiecesRow18564 : CompactCapOn 18564 18598 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece18564_0 (CompactPieceBound.join piece18564_1 piece18564_2)) (CompactPieceBound.join piece18564_3 (CompactPieceBound.join piece18564_4 piece18564_5))) (CompactPieceBound.join (CompactPieceBound.join piece18564_6 (CompactPieceBound.join piece18564_7 piece18564_8)) (CompactPieceBound.join (CompactPieceBound.join piece18564_9 piece18564_10) (CompactPieceBound.join piece18564_11 piece18564_12))))
    (CompactPieceBound.join (CompactPieceBound.join piece18564_13 (CompactPieceBound.join piece18564_14 piece18564_15)) (CompactPieceBound.join (CompactPieceBound.join piece18564_16 piece18564_17) (CompactPieceBound.join piece18564_18 piece18564_19))) (by prawitz_kernel_rfl)

private theorem piece18598_0 : CompactPieceBound false 18598 18667 18598000 21605207 ⟨false,897022511005800⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_1 : CompactPieceBound false 18598 18667 21605207 25098679 ⟨false,1040725335775067⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_2 : CompactPieceBound false 18598 18667 25098679 29157039 ⟨false,1207095290972078⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_3 : CompactPieceBound false 18598 18667 29157039 33871628 ⟨false,1399546504145902⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_4 : CompactPieceBound false 18598 18667 33871628 39348555 ⟨false,1621925347522291⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_5 : CompactPieceBound false 18598 18667 39348555 45711095 ⟨false,1878528144863675⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_6 : CompactPieceBound false 18598 18667 45711095 53102450 ⟨false,2174081356244497⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_7 : CompactPieceBound false 18598 18667 53102450 61688974 ⟨false,2513689186012958⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_8 : CompactPieceBound false 18598 18667 61688974 71663922 ⟨false,2902706103666044⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_9 : CompactPieceBound false 18598 18667 71663922 83251798 ⟨false,3346494627646463⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_10 : CompactPieceBound false 18598 18667 83251798 96713407 ⟨false,3850013873523518⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_11 : CompactPieceBound false 18598 18667 96713407 112351746 ⟨false,4417158624694149⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_12 : CompactPieceBound false 18598 18667 112351746 130518775 ⟨false,5049702635652590⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_13 : CompactPieceBound false 18598 18667 130518775 151623379 ⟨false,5745770904240898⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_14 : CompactPieceBound false 18598 18667 151623379 176140563 ⟨false,6497591717994684⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_15 : CompactPieceBound false 18598 18667 176140563 204622133 ⟨false,7288441404320521⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_16 : CompactPieceBound false 18598 18667 204622133 237709118 ⟨false,8088770266032949⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_17 : CompactPieceBound false 18598 18667 237709118 276146215 ⟨false,8851875769844429⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_18 : CompactPieceBound false 18598 18667 276146215 320798516 ⟨false,9508974496453510⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_19 : CompactPieceBound false 18598 18667 320798516 372671018 ⟨false,9944158140283239⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_20 : CompactPieceBound false 18598 18667 372671018 432931217 ⟨false,10032363225736141⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_21 : CompactPieceBound false 18598 18667 432931217 502935381 ⟨false,9646602181644950⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_22 : CompactPieceBound false 18598 18667 502935381 584259094 ⟨false,8694424905418401⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_23 : CompactPieceBound false 18598 18667 584259094 678732710 ⟨false,7190570341969294⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_24 : CompactPieceBound false 18598 18667 678732710 788482539 ⟨false,5320432090811192⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_25 : CompactPieceBound false 18598 18667 788482539 904544000 ⟨false,3208615517700774⟩ :=
  compactPieceCheck_sound (rate := 640) (fuel := 88) (by prawitz_kernel_rfl)

private theorem piece18598_26 : CompactPieceBound true 18598 18667 902336000 1017304709 ⟨false,1286120195208661⟩ :=
  compactPieceCheck_sound (rate := 800) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_27 : CompactPieceBound true 18598 18667 1017304709 1146921860 ⟨false,631766852124864⟩ :=
  compactPieceCheck_sound (rate := 800) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_28 : CompactPieceBound true 18598 18667 1146921860 1293053832 ⟨false,284575722386724⟩ :=
  compactPieceCheck_sound (rate := 800) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_29 : CompactPieceBound true 18598 18667 1293053832 1457804828 ⟨false,120147211121790⟩ :=
  compactPieceCheck_sound (rate := 800) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_30 : CompactPieceBound true 18598 18667 1457804828 1643547132 ⟨false,49872650704245⟩ :=
  compactPieceCheck_sound (rate := 800) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_31 : CompactPieceBound true 18598 18667 1643547132 1852955310 ⟨false,22287336919117⟩ :=
  compactPieceCheck_sound (rate := 800) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_32 : CompactPieceBound true 18598 18667 1852955310 2089044670 ⟨false,12522539151351⟩ :=
  compactPieceCheck_sound (rate := 800) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_33 : CompactPieceBound true 18598 18667 2089044670 2355214740 ⟨false,11785789394363⟩ :=
  compactPieceCheck_sound (rate := 800) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_34 : CompactPieceBound true 18598 18667 2355214740 2655298169 ⟨false,29556319937202⟩ :=
  compactPieceCheck_sound (rate := 800) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_35 : CompactPieceBound true 18598 18667 2655298169 2993615931 ⟨false,189580062998733⟩ :=
  compactPieceCheck_sound (rate := 800) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_36 : CompactPieceBound true 18598 18667 2993615931 3375039561 ⟨false,1481470297258011⟩ :=
  compactPieceCheck_sound (rate := 800) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_37 : CompactPieceBound true 18598 18667 3375039561 3805061279 ⟨false,3837474255271889⟩ :=
  compactPieceCheck_sound (rate := 800) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece18598_38 : CompactPieceBound true 18598 18667 3805061279 3840000000 ⟨false,50939525512078⟩ :=
  compactPieceCheck_sound (rate := 800) (fuel := 8) (by prawitz_kernel_rfl)

private theorem compactPiecesRow18598 : CompactCapOn 18598 18667 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece18598_0 (CompactPieceBound.join piece18598_1 piece18598_2)) (CompactPieceBound.join piece18598_3 (CompactPieceBound.join piece18598_4 piece18598_5))) (CompactPieceBound.join (CompactPieceBound.join piece18598_6 (CompactPieceBound.join piece18598_7 piece18598_8)) (CompactPieceBound.join (CompactPieceBound.join piece18598_9 piece18598_10) (CompactPieceBound.join piece18598_11 piece18598_12)))) (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece18598_13 (CompactPieceBound.join piece18598_14 piece18598_15)) (CompactPieceBound.join piece18598_16 (CompactPieceBound.join piece18598_17 piece18598_18))) (CompactPieceBound.join (CompactPieceBound.join piece18598_19 (CompactPieceBound.join piece18598_20 piece18598_21)) (CompactPieceBound.join (CompactPieceBound.join piece18598_22 piece18598_23) (CompactPieceBound.join piece18598_24 piece18598_25)))))
    (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece18598_26 (CompactPieceBound.join piece18598_27 piece18598_28)) (CompactPieceBound.join piece18598_29 (CompactPieceBound.join piece18598_30 piece18598_31))) (CompactPieceBound.join (CompactPieceBound.join piece18598_32 (CompactPieceBound.join piece18598_33 piece18598_34)) (CompactPieceBound.join (CompactPieceBound.join piece18598_35 piece18598_36) (CompactPieceBound.join piece18598_37 piece18598_38)))) (by prawitz_kernel_rfl)

theorem compactPrawitzRows19 : CompactCapOn 18564 18667 :=
  (CompactCapOn.join compactPiecesRow18564 compactPiecesRow18598)

end BerryEsseen
