module

public import BerryEsseen.Certificates.CompactGridPieces
public import BerryEsseen.Certificates.PrawitzQuadrature

@[expose] public section
namespace BerryEsseen

private theorem piece17364_0 : CompactPieceBound false 17364 17429 17364000 23427930 ⟨false,1808265373890675⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17364_1 : CompactPieceBound false 17364 17429 23427930 31609553 ⟨false,2432241935151217⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17364_2 : CompactPieceBound false 17364 17429 31609553 42648421 ⟨false,3266136325638805⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17364_3 : CompactPieceBound false 17364 17429 42648421 57542368 ⟨false,4374161057401932⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17364_4 : CompactPieceBound false 17364 17429 57542368 77637688 ⟨false,5832043978173982⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17364_5 : CompactPieceBound false 17364 17429 77637688 104750855 ⟨false,7717786930029991⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17364_6 : CompactPieceBound false 17364 17429 104750855 141332683 ⟨false,10083705561783454⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17364_7 : CompactPieceBound false 17364 17429 141332683 190689887 ⟨false,12888574797458626⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17364_8 : CompactPieceBound false 17364 17429 190689887 257283984 ⟨false,15858266081400850⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17364_9 : CompactPieceBound false 17364 17429 257283984 347134577 ⟨false,18243980406852304⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17364_10 : CompactPieceBound false 17364 17429 347134577 468363474 ⟨false,18494042889478644⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17364_11 : CompactPieceBound false 17364 17429 468363474 631928837 ⟨false,14930271730605910⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17364_12 : CompactPieceBound false 17364 17429 631928837 852615722 ⟨false,8149982950353364⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17364_13 : CompactPieceBound false 17364 17429 852615722 864928000 ⟨false,219063174554689⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 5) (by prawitz_kernel_rfl)

private theorem piece17364_14 : CompactPieceBound true 17364 17429 862848000 1096566261 ⟨false,1486682571150493⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17364_15 : CompactPieceBound true 17364 17429 1096566261 1393591431 ⟨false,271256758153892⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17364_16 : CompactPieceBound true 17364 17429 1393591431 1771071353 ⟨false,38162212679608⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17364_17 : CompactPieceBound true 17364 17429 1771071353 2250798678 ⟨false,8407862222508⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17364_18 : CompactPieceBound true 17364 17429 2250798678 2860469009 ⟨false,48301147940457⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17364_19 : CompactPieceBound true 17364 17429 2860469009 3635279813 ⟨false,3599794405772071⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17364_20 : CompactPieceBound true 17364 17429 3635279813 3840000000 ⟨false,1301581852276514⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 22) (by prawitz_kernel_rfl)

private theorem compactPiecesRow17364 : CompactCapOn 17364 17429 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece17364_0 (CompactPieceBound.join piece17364_1 piece17364_2)) (CompactPieceBound.join (CompactPieceBound.join piece17364_3 piece17364_4) (CompactPieceBound.join piece17364_5 piece17364_6))) (CompactPieceBound.join (CompactPieceBound.join piece17364_7 (CompactPieceBound.join piece17364_8 piece17364_9)) (CompactPieceBound.join (CompactPieceBound.join piece17364_10 piece17364_11) (CompactPieceBound.join piece17364_12 piece17364_13))))
    (CompactPieceBound.join (CompactPieceBound.join piece17364_14 (CompactPieceBound.join piece17364_15 piece17364_16)) (CompactPieceBound.join (CompactPieceBound.join piece17364_17 piece17364_18) (CompactPieceBound.join piece17364_19 piece17364_20))) (by prawitz_kernel_rfl)

private theorem piece17429_0 : CompactPieceBound false 17429 17494 17429000 23515627 ⟨false,1814997562090056⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_1 : CompactPieceBound false 17429 17494 23515627 31727873 ⟨false,2441280184018859⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_2 : CompactPieceBound false 17429 17494 31727873 42808066 ⟨false,3278245170339930⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_3 : CompactPieceBound false 17429 17494 42808066 57757768 ⟨false,4390322925198127⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_4 : CompactPieceBound false 17429 17494 57757768 77928316 ⟨false,5853497755547968⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_5 : CompactPieceBound false 17429 17494 77928316 105142976 ⟨false,7746014407090098⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_6 : CompactPieceBound false 17429 17494 105142976 141861741 ⟨false,10120333444811075⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_7 : CompactPieceBound false 17429 17494 141861741 191403713 ⟨false,12935067958459085⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_8 : CompactPieceBound false 17429 17494 191403713 258247104 ⟨false,15915309340652377⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_9 : CompactPieceBound false 17429 17494 258247104 348434044 ⟨false,18310730499131029⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_10 : CompactPieceBound false 17429 17494 348434044 470116748 ⟨false,18565511128800049⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_11 : CompactPieceBound false 17429 17494 470116748 634294393 ⟨false,14996298093784550⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_12 : CompactPieceBound false 17429 17494 634294393 855807397 ⟨false,8197689571694995⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_13 : CompactPieceBound false 17429 17494 855807397 867008000 ⟨false,200820398670736⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 5) (by prawitz_kernel_rfl)

private theorem piece17429_14 : CompactPieceBound true 17429 17494 864928000 1043111499 ⟨false,1343165639484126⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_15 : CompactPieceBound true 17429 17494 1043111499 1258002521 ⟨false,375062149377336⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_16 : CompactPieceBound true 17429 17494 1258002521 1517163179 ⟨false,84916906912275⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_17 : CompactPieceBound true 17429 17494 1517163179 1829713441 ⟨false,18602844863993⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_18 : CompactPieceBound true 17429 17494 1829713441 2206652085 ⟨false,6521632844105⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_19 : CompactPieceBound true 17429 17494 2206652085 2661243745 ⟨false,15120180184889⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_20 : CompactPieceBound true 17429 17494 2661243745 3209485688 ⟨false,471122566502763⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17429_21 : CompactPieceBound true 17429 17494 3209485688 3840000000 ⟨false,4460073776162492⟩ :=
  compactPieceCheck_sound (rate := 512) (fuel := 92) (by prawitz_kernel_rfl)

private theorem compactPiecesRow17429 : CompactCapOn 17429 17494 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece17429_0 (CompactPieceBound.join piece17429_1 piece17429_2)) (CompactPieceBound.join (CompactPieceBound.join piece17429_3 piece17429_4) (CompactPieceBound.join piece17429_5 piece17429_6))) (CompactPieceBound.join (CompactPieceBound.join piece17429_7 (CompactPieceBound.join piece17429_8 piece17429_9)) (CompactPieceBound.join (CompactPieceBound.join piece17429_10 piece17429_11) (CompactPieceBound.join piece17429_12 piece17429_13))))
    (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece17429_14 piece17429_15) (CompactPieceBound.join piece17429_16 piece17429_17)) (CompactPieceBound.join (CompactPieceBound.join piece17429_18 piece17429_19) (CompactPieceBound.join piece17429_20 piece17429_21))) (by prawitz_kernel_rfl)

private theorem piece17494_0 : CompactPieceBound false 17494 17559 17494000 22232519 ⟨false,1413361616488706⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_1 : CompactPieceBound false 17494 17559 22232519 28254558 ⟨false,1792134341527941⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_2 : CompactPieceBound false 17494 17559 28254558 35907775 ⟨false,2270352802387456⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_3 : CompactPieceBound false 17494 17559 35907775 45634008 ⟨false,2872356992552425⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_4 : CompactPieceBound false 17494 17559 45634008 57994769 ⟨false,3626815733352580⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_5 : CompactPieceBound false 17494 17559 57994769 73703674 ⟨false,4565887828381205⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_6 : CompactPieceBound false 17494 17559 73703674 93667617 ⟨false,5722341001961495⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_7 : CompactPieceBound false 17494 17559 93667617 119039165 ⟨false,7122644905905459⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_8 : CompactPieceBound false 17494 17559 119039165 151283065 ⟨false,8772446124794115⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_9 : CompactPieceBound false 17494 17559 151283065 192260820 ⟨false,10629129953582952⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_10 : CompactPieceBound false 17494 17559 192260820 244338161 ⟨false,12555617913791919⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_11 : CompactPieceBound false 17494 17559 244338161 310521611 ⟨false,14255284192771580⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_12 : CompactPieceBound false 17494 17559 310521611 394632073 ⟨false,15145636060257635⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_13 : CompactPieceBound false 17494 17559 394632073 501525406 ⟨false,14442016926731542⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_14 : CompactPieceBound false 17494 17559 501525406 637372766 ⟨false,11586276815743534⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_15 : CompactPieceBound false 17494 17559 637372766 810016893 ⟨false,7119344565846819⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_16 : CompactPieceBound false 17494 17559 810016893 869088000 ⟨false,1236313186222241⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 29) (by prawitz_kernel_rfl)

private theorem piece17494_17 : CompactPieceBound true 17494 17559 867008000 1101853072 ⟨false,1531043878870843⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_18 : CompactPieceBound true 17494 17559 1101853072 1400310269 ⟨false,284118030926423⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_19 : CompactPieceBound true 17494 17559 1400310269 1779610108 ⟨false,41083630893725⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_20 : CompactPieceBound true 17494 17559 1779610108 2261650314 ⟨false,9502450572310⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_21 : CompactPieceBound true 17494 17559 2261650314 2874260018 ⟨false,58042920619965⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_22 : CompactPieceBound true 17494 17559 2874260018 3652806369 ⟨false,3856779251063386⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17494_23 : CompactPieceBound true 17494 17559 3652806369 3840000000 ⟨false,1129941246446357⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 21) (by prawitz_kernel_rfl)

private theorem compactPiecesRow17494 : CompactCapOn 17494 17559 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece17494_0 piece17494_1) (CompactPieceBound.join piece17494_2 piece17494_3)) (CompactPieceBound.join (CompactPieceBound.join piece17494_4 piece17494_5) (CompactPieceBound.join piece17494_6 piece17494_7))) (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece17494_8 piece17494_9) (CompactPieceBound.join piece17494_10 piece17494_11)) (CompactPieceBound.join (CompactPieceBound.join piece17494_12 piece17494_13) (CompactPieceBound.join piece17494_14 (CompactPieceBound.join piece17494_15 piece17494_16)))))
    (CompactPieceBound.join (CompactPieceBound.join piece17494_17 (CompactPieceBound.join piece17494_18 piece17494_19)) (CompactPieceBound.join (CompactPieceBound.join piece17494_20 piece17494_21) (CompactPieceBound.join piece17494_22 piece17494_23))) (by prawitz_kernel_rfl)

theorem compactPrawitzRows11 : CompactCapOn 17364 17559 :=
  (CompactCapOn.join compactPiecesRow17364 (CompactCapOn.join compactPiecesRow17429 compactPiecesRow17494))

end BerryEsseen
