module

public import BerryEsseen.Certificates.CompactGridPieces
public import BerryEsseen.Certificates.PrawitzQuadrature

@[expose] public section
namespace BerryEsseen

private theorem piece19593_0 : CompactPieceBound false 19593 19739 19593000 26435357 ⟨false,2039045573589990⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19593_1 : CompactPieceBound false 19593 19739 26435357 35667255 ⟨false,2742051610845769⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19593_2 : CompactPieceBound false 19593 19739 35667255 48123190 ⟨false,3681100079413883⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19593_3 : CompactPieceBound false 19593 19739 48123190 64929074 ⟨false,4928047014310616⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19593_4 : CompactPieceBound false 19593 19739 64929074 87604042 ⟨false,6567406139419413⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19593_5 : CompactPieceBound false 19593 19739 87604042 118197728 ⟨false,8685822072104855⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19593_6 : CompactPieceBound false 19593 19739 118197728 159475569 ⟨false,11340830643101199⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19593_7 : CompactPieceBound false 19593 19739 159475569 215168768 ⟨false,14485788383712690⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19593_8 : CompactPieceBound false 19593 19739 215168768 290311565 ⟨false,17818041050912903⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19593_9 : CompactPieceBound false 19593 19739 290311565 391696296 ⟨false,20511641770936338⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19593_10 : CompactPieceBound false 19593 19739 391696296 528487367 ⟨false,20866611176591621⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19593_11 : CompactPieceBound false 19593 19739 528487367 713049652 ⟨false,17046672360931674⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19593_12 : CompactPieceBound false 19593 19739 713049652 938848000 ⟨false,9128763264450322⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 89) (by prawitz_kernel_rfl)

private theorem piece19593_13 : CompactPieceBound true 19593 19739 934176000 1260415923 ⟨false,2550046411448952⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19593_14 : CompactPieceBound true 19593 19739 1260415923 1700587799 ⟨false,392110618170273⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19593_15 : CompactPieceBound true 19593 19739 1700587799 2294479807 ⟨false,68189128350540⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19593_16 : CompactPieceBound true 19593 19739 2294479807 3095775254 ⟨false,415927684043170⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19593_17 : CompactPieceBound true 19593 19739 3095775254 3840000000 ⟨false,4520493190199687⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 70) (by prawitz_kernel_rfl)

private theorem compactPiecesRow19593 : CompactCapOn 19593 19739 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece19593_0 (CompactPieceBound.join piece19593_1 piece19593_2)) (CompactPieceBound.join piece19593_3 (CompactPieceBound.join piece19593_4 piece19593_5))) (CompactPieceBound.join (CompactPieceBound.join piece19593_6 (CompactPieceBound.join piece19593_7 piece19593_8)) (CompactPieceBound.join (CompactPieceBound.join piece19593_9 piece19593_10) (CompactPieceBound.join piece19593_11 piece19593_12))))
    (CompactPieceBound.join (CompactPieceBound.join piece19593_13 piece19593_14) (CompactPieceBound.join piece19593_15 (CompactPieceBound.join piece19593_16 piece19593_17))) (by prawitz_kernel_rfl)

private theorem piece19739_0 : CompactPieceBound false 19739 19887 19739000 28699044 ⟨false,2668927588246877⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19739_1 : CompactPieceBound false 19739 19887 28699044 41726312 ⟨false,3862385605675659⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19739_2 : CompactPieceBound false 19739 19887 41726312 60667036 ⟨false,5571201235923841⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19739_3 : CompactPieceBound false 19739 19887 60667036 88205501 ⟨false,7987654140243967⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19739_4 : CompactPieceBound false 19739 19887 88205501 128244473 ⟨false,11322400168851189⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19739_5 : CompactPieceBound false 19739 19887 128244473 186458284 ⟨false,15700640595846621⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19739_6 : CompactPieceBound false 19739 19887 186458284 271097027 ⟨false,20857399183823217⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19739_7 : CompactPieceBound false 19739 19887 271097027 394155747 ⟨false,25442468803074603⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19739_8 : CompactPieceBound false 19739 19887 394155747 573074382 ⟨false,25892805305862646⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19739_9 : CompactPieceBound false 19739 19887 573074382 833209347 ⟨false,18277678670193057⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19739_10 : CompactPieceBound false 19739 19887 833209347 943584000 ⟨false,3359751887612467⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 32) (by prawitz_kernel_rfl)

private theorem piece19739_11 : CompactPieceBound true 19739 19887 938848000 1266719506 ⟨false,2608366601258415⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19739_12 : CompactPieceBound true 19739 19887 1266719506 1709092770 ⟨false,407076223961989⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19739_13 : CompactPieceBound true 19739 19887 1709092770 2305954949 ⟨false,72586897034737⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19739_14 : CompactPieceBound true 19739 19887 2305954949 3111257829 ⟨false,448688366857932⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19739_15 : CompactPieceBound true 19739 19887 3111257829 3840000000 ⟨false,4378472742513035⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 68) (by prawitz_kernel_rfl)

private theorem compactPiecesRow19739 : CompactCapOn 19739 19887 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece19739_0 piece19739_1) (CompactPieceBound.join piece19739_2 (CompactPieceBound.join piece19739_3 piece19739_4))) (CompactPieceBound.join (CompactPieceBound.join piece19739_5 (CompactPieceBound.join piece19739_6 piece19739_7)) (CompactPieceBound.join piece19739_8 (CompactPieceBound.join piece19739_9 piece19739_10))))
    (CompactPieceBound.join (CompactPieceBound.join piece19739_11 piece19739_12) (CompactPieceBound.join piece19739_13 (CompactPieceBound.join piece19739_14 piece19739_15))) (by prawitz_kernel_rfl)

private theorem piece19887_0 : CompactPieceBound false 19887 20036 19887000 32100392 ⟨false,3635522713736096⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19887_1 : CompactPieceBound false 19887 20036 32100392 51814545 ⟨false,5826739458792549⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19887_2 : CompactPieceBound false 19887 20036 51814545 83636012 ⟨false,9271555109401025⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19887_3 : CompactPieceBound false 19887 20036 83636012 135000393 ⟨false,14517964529521952⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19887_4 : CompactPieceBound false 19887 20036 135000393 217909836 ⟨false,21907183931982377⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19887_5 : CompactPieceBound false 19887 20036 217909836 351737508 ⟨false,30303519592765040⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19887_6 : CompactPieceBound false 19887 20036 351737508 567754471 ⟨false,33722097199765555⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19887_7 : CompactPieceBound false 19887 20036 567754471 916436679 ⟨false,22108137272061149⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19887_8 : CompactPieceBound false 19887 20036 916436679 948352000 ⟨false,811745267309560⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 7) (by prawitz_kernel_rfl)

private theorem piece19887_9 : CompactPieceBound true 19887 20036 943584000 1273109448 ⟨false,2666957701537203⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19887_10 : CompactPieceBound true 19887 20036 1273109448 1717714256 ⟨false,422377268268649⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19887_11 : CompactPieceBound true 19887 20036 1717714256 2317587298 ⟨false,77213503483993⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19887_12 : CompactPieceBound true 19887 20036 2317587298 3126952514 ⟨false,483588414207660⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece19887_13 : CompactPieceBound true 19887 20036 3126952514 3840000000 ⟨false,4239076834986247⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 66) (by prawitz_kernel_rfl)

private theorem compactPiecesRow19887 : CompactCapOn 19887 20036 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece19887_0 piece19887_1) (CompactPieceBound.join piece19887_2 piece19887_3)) (CompactPieceBound.join (CompactPieceBound.join piece19887_4 piece19887_5) (CompactPieceBound.join piece19887_6 (CompactPieceBound.join piece19887_7 piece19887_8))))
    (CompactPieceBound.join (CompactPieceBound.join piece19887_9 piece19887_10) (CompactPieceBound.join piece19887_11 (CompactPieceBound.join piece19887_12 piece19887_13))) (by prawitz_kernel_rfl)

private theorem piece20036_0 : CompactPieceBound false 20036 20186 20036000 32340908 ⟨false,3662578817248307⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20036_1 : CompactPieceBound false 20036 20186 32340908 52202778 ⟨false,5869920282723300⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20036_2 : CompactPieceBound false 20036 20186 52202778 84262673 ⟨false,9339798197720930⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20036_3 : CompactPieceBound false 20036 20186 84262673 136011917 ⟨false,14623674084196574⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20036_4 : CompactPieceBound false 20036 20186 136011917 219542585 ⟨false,22064071771097901⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20036_5 : CompactPieceBound false 20036 20186 219542585 354373001 ⟨false,30515960403510188⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20036_6 : CompactPieceBound false 20036 20186 354373001 572008535 ⟨false,33955605404248352⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20036_7 : CompactPieceBound false 20036 20186 572008535 923303345 ⟨false,22276668055590505⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20036_8 : CompactPieceBound false 20036 20186 923303345 953152000 ⟨false,764358469942731⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 7) (by prawitz_kernel_rfl)

private theorem piece20036_9 : CompactPieceBound true 20036 20186 948352000 1378836322 ⟨false,2935975357224838⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20036_10 : CompactPieceBound true 20036 20186 1378836322 2004729925 ⟨false,292317011465397⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20036_11 : CompactPieceBound true 20036 20186 2004729925 2914734727 ⟨false,208473248129805⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20036_12 : CompactPieceBound true 20036 20186 2914734727 3840000000 ⟨false,4512203200863592⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 71) (by prawitz_kernel_rfl)

private theorem compactPiecesRow20036 : CompactCapOn 20036 20186 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece20036_0 piece20036_1) (CompactPieceBound.join piece20036_2 piece20036_3)) (CompactPieceBound.join (CompactPieceBound.join piece20036_4 piece20036_5) (CompactPieceBound.join piece20036_6 (CompactPieceBound.join piece20036_7 piece20036_8))))
    (CompactPieceBound.join (CompactPieceBound.join piece20036_9 piece20036_10) (CompactPieceBound.join piece20036_11 piece20036_12)) (by prawitz_kernel_rfl)

private theorem piece20186_0 : CompactPieceBound false 20186 20337 20186000 36712615 ⟨false,4914786111233186⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20186_1 : CompactPieceBound false 20186 20337 36712615 66769893 ⟨false,8840943304741628⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20186_2 : CompactPieceBound false 20186 20337 66769893 121435650 ⟨false,15649498090491395⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20186_3 : CompactPieceBound false 20186 20337 121435650 220857340 ⟨false,26487609553211177⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20186_4 : CompactPieceBound false 20186 20337 220857340 401677525 ⟨false,39387146014498636⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20186_5 : CompactPieceBound false 20186 20337 401677525 730538751 ⟨false,39367099942643649⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20186_6 : CompactPieceBound false 20186 20337 730538751 957984000 ⟨false,9629867097047878⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 44) (by prawitz_kernel_rfl)

private theorem piece20186_7 : CompactPieceBound true 20186 20337 953152000 1385815185 ⟨false,3002912087285147⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20186_8 : CompactPieceBound true 20186 20337 1385815185 2014876697 ⟨false,305029929974463⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20186_9 : CompactPieceBound true 20186 20337 2014876697 2929487406 ⟨false,225994197760181⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20186_10 : CompactPieceBound true 20186 20337 2929487406 3840000000 ⟨false,4399557160547445⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 70) (by prawitz_kernel_rfl)

private theorem compactPiecesRow20186 : CompactCapOn 20186 20337 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join piece20186_0 (CompactPieceBound.join piece20186_1 piece20186_2)) (CompactPieceBound.join (CompactPieceBound.join piece20186_3 piece20186_4) (CompactPieceBound.join piece20186_5 piece20186_6)))
    (CompactPieceBound.join (CompactPieceBound.join piece20186_7 piece20186_8) (CompactPieceBound.join piece20186_9 piece20186_10)) (by prawitz_kernel_rfl)

private theorem piece20337_0 : CompactPieceBound false 20337 20489 20337000 36987238 ⟨false,4951276570846097⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20337_1 : CompactPieceBound false 20337 20489 36987238 67269350 ⟨false,8906182888303491⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20337_2 : CompactPieceBound false 20337 20489 67269350 122344024 ⟨false,15763710383388856⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20337_3 : CompactPieceBound false 20337 20489 122344024 222509423 ⟨false,26677252600013157⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20337_4 : CompactPieceBound false 20337 20489 222509423 404682197 ⟨false,39661783315512652⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20337_5 : CompactPieceBound false 20337 20489 404682197 736003410 ⟨false,39643791174937646⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20337_6 : CompactPieceBound false 20337 20489 736003410 962848000 ⟨false,9654327691153371⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 44) (by prawitz_kernel_rfl)

private theorem piece20337_7 : CompactPieceBound true 20337 20489 957984000 1546322830 ⟨false,3257101979497272⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20337_8 : CompactPieceBound true 20337 20489 1546322830 2495985665 ⟨false,209713988639684⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece20337_9 : CompactPieceBound true 20337 20489 2495985665 3840000000 ⟨false,4568429577686594⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 87) (by prawitz_kernel_rfl)

private theorem compactPiecesRow20337 : CompactCapOn 20337 20489 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join piece20337_0 (CompactPieceBound.join piece20337_1 piece20337_2)) (CompactPieceBound.join (CompactPieceBound.join piece20337_3 piece20337_4) (CompactPieceBound.join piece20337_5 piece20337_6)))
    (CompactPieceBound.join piece20337_7 (CompactPieceBound.join piece20337_8 piece20337_9)) (by prawitz_kernel_rfl)

theorem compactPrawitzRows23 : CompactCapOn 19593 20489 :=
  (CompactCapOn.join (CompactCapOn.join compactPiecesRow19593 (CompactCapOn.join compactPiecesRow19739 compactPiecesRow19887)) (CompactCapOn.join compactPiecesRow20036 (CompactCapOn.join compactPiecesRow20186 compactPiecesRow20337)))

end BerryEsseen
