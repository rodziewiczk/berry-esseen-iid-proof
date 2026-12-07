module

public import BerryEsseen.Certificates.CompactGridPieces
public import BerryEsseen.Certificates.PrawitzQuadrature

@[expose] public section
namespace BerryEsseen

private theorem piece15531_0 : CompactPieceBound false 15531 15647 15531000 28246472 ⟨false,3787832988948749⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15531_1 : CompactPieceBound false 15531 15647 28246472 51372350 ⟨false,6823100047279259⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15531_2 : CompactPieceBound false 15531 15647 51372350 93431834 ⟨false,12106920124063521⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15531_3 : CompactPieceBound false 15531 15647 93431834 169926250 ⟨false,20570316687830843⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15531_4 : CompactPieceBound false 15531 15647 169926250 309048149 ⟨false,30675109313783725⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15531_5 : CompactPieceBound false 15531 15647 309048149 562071882 ⟨false,30173663843856996⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15531_6 : CompactPieceBound false 15531 15647 562071882 807904000 ⟨false,8007596914611239⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 59) (by prawitz_kernel_rfl)

private theorem piece15531_7 : CompactPieceBound true 15531 15647 804192000 1298080590 ⟨false,1110572979097111⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15531_8 : CompactPieceBound true 15531 15647 1298080590 2095287256 ⟨false,14588910127047⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15531_9 : CompactPieceBound true 15531 15647 2095287256 3382092583 ⟨false,715209498525000⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15531_10 : CompactPieceBound true 15531 15647 3382092583 3840000000 ⟨false,3246223422801405⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 26) (by prawitz_kernel_rfl)

private theorem compactPiecesRow15531 : CompactCapOn 15531 15647 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join piece15531_0 (CompactPieceBound.join piece15531_1 piece15531_2)) (CompactPieceBound.join (CompactPieceBound.join piece15531_3 piece15531_4) (CompactPieceBound.join piece15531_5 piece15531_6)))
    (CompactPieceBound.join (CompactPieceBound.join piece15531_7 piece15531_8) (CompactPieceBound.join piece15531_9 piece15531_10)) (by prawitz_kernel_rfl)

private theorem piece15647_0 : CompactPieceBound false 15647 15764 15647000 28457443 ⟨false,3815963069253063⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15647_1 : CompactPieceBound false 15647 15764 28457443 51756047 ⟨false,6873539674826405⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15647_2 : CompactPieceBound false 15647 15764 51756047 94129679 ⟨false,12195722736931805⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15647_3 : CompactPieceBound false 15647 15764 94129679 171195430 ⟨false,20719552317480267⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15647_4 : CompactPieceBound false 15647 15764 171195430 311356432 ⟨false,30898704208092609⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15647_5 : CompactPieceBound false 15647 15764 311356432 566269999 ⟨false,30419475273535435⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15647_6 : CompactPieceBound false 15647 15764 566269999 811648000 ⟨false,8070445389975075⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 58) (by prawitz_kernel_rfl)

private theorem piece15647_7 : CompactPieceBound true 15647 15764 807904000 1304072287 ⟨false,1150589858670206⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15647_8 : CompactPieceBound true 15647 15764 1304072287 2104958714 ⟨false,15893571537364⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15647_9 : CompactPieceBound true 15647 15764 2104958714 3397703704 ⟨false,828978312951302⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15647_10 : CompactPieceBound true 15647 15764 3397703704 3840000000 ⟨false,3206465021347341⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 25) (by prawitz_kernel_rfl)

private theorem compactPiecesRow15647 : CompactCapOn 15647 15764 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join piece15647_0 (CompactPieceBound.join piece15647_1 piece15647_2)) (CompactPieceBound.join (CompactPieceBound.join piece15647_3 piece15647_4) (CompactPieceBound.join piece15647_5 piece15647_6)))
    (CompactPieceBound.join (CompactPieceBound.join piece15647_7 piece15647_8) (CompactPieceBound.join piece15647_9 piece15647_10)) (by prawitz_kernel_rfl)

private theorem piece15764_0 : CompactPieceBound false 15764 15882 15764000 28670234 ⟨false,3844333601565543⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15764_1 : CompactPieceBound false 15764 15882 28670234 52143049 ⟨false,6924405036573395⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15764_2 : CompactPieceBound false 15764 15882 52143049 94833523 ⟨false,12285262098214349⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15764_3 : CompactPieceBound false 15764 15882 94833523 172475531 ⟨false,20870006028056729⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15764_4 : CompactPieceBound false 15764 15882 172475531 313684573 ⟨false,31124138899260783⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15764_5 : CompactPieceBound false 15764 15882 313684573 570504228 ⟨false,30667815524718203⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15764_6 : CompactPieceBound false 15764 15882 570504228 815424000 ⟨false,8133432935162141⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 58) (by prawitz_kernel_rfl)

private theorem piece15764_7 : CompactPieceBound true 15764 15882 811648000 1180078431 ⟨false,1153393718574200⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15764_8 : CompactPieceBound true 15764 15882 1180078431 1715750081 ⟨false,46230334974747⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15764_9 : CompactPieceBound true 15764 15882 1715750081 2494578573 ⟨false,2557653666972⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15764_10 : CompactPieceBound true 15764 15882 2494578573 3626939829 ⟨false,2665191802006916⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15764_11 : CompactPieceBound true 15764 15882 3626939829 3840000000 ⟨false,1354029883645901⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 15) (by prawitz_kernel_rfl)

private theorem compactPiecesRow15764 : CompactCapOn 15764 15882 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join piece15764_0 (CompactPieceBound.join piece15764_1 piece15764_2)) (CompactPieceBound.join (CompactPieceBound.join piece15764_3 piece15764_4) (CompactPieceBound.join piece15764_5 piece15764_6)))
    (CompactPieceBound.join (CompactPieceBound.join piece15764_7 piece15764_8) (CompactPieceBound.join piece15764_9 (CompactPieceBound.join piece15764_10 piece15764_11))) (by prawitz_kernel_rfl)

private theorem piece15882_0 : CompactPieceBound false 15882 16001 15882000 25635756 ⟨false,2907312675267107⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15882_1 : CompactPieceBound false 15882 16001 25635756 41379703 ⟨false,4663474454239097⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15882_2 : CompactPieceBound false 15882 16001 41379703 66792682 ⟨false,7430325050142458⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15882_3 : CompactPieceBound false 15882 16001 66792682 107812859 ⟨false,11658560284190204⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15882_4 : CompactPieceBound false 15882 16001 107812859 174025280 ⟨false,17642710647484224⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15882_5 : CompactPieceBound false 15882 16001 174025280 280901573 ⟨false,24462478121012265⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15882_6 : CompactPieceBound false 15882 16001 280901573 453415160 ⟨false,27094051481679473⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15882_7 : CompactPieceBound false 15882 16001 453415160 731876715 ⟨false,17054325611256592⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15882_8 : CompactPieceBound false 15882 16001 731876715 819232000 ⟨false,1615090419286767⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 23) (by prawitz_kernel_rfl)

private theorem piece15882_9 : CompactPieceBound true 15882 16001 815424000 1185568468 ⟨false,1193634951923538⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15882_10 : CompactPieceBound true 15882 16001 1185568468 1723732209 ⟨false,49475778093687⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15882_11 : CompactPieceBound true 15882 16001 1723732209 2506184024 ⟨false,3019806505457⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15882_12 : CompactPieceBound true 15882 16001 2506184024 3643813329 ⟨false,2895213658820540⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15882_13 : CompactPieceBound true 15882 16001 3643813329 3840000000 ⟨false,1199690943423528⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 14) (by prawitz_kernel_rfl)

private theorem compactPiecesRow15882 : CompactCapOn 15882 16001 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece15882_0 piece15882_1) (CompactPieceBound.join piece15882_2 piece15882_3)) (CompactPieceBound.join (CompactPieceBound.join piece15882_4 piece15882_5) (CompactPieceBound.join piece15882_6 (CompactPieceBound.join piece15882_7 piece15882_8))))
    (CompactPieceBound.join (CompactPieceBound.join piece15882_9 piece15882_10) (CompactPieceBound.join piece15882_11 (CompactPieceBound.join piece15882_12 piece15882_13))) (by prawitz_kernel_rfl)

private theorem piece16001_0 : CompactPieceBound false 16001 16121 16001000 25827843 ⟨false,2928980014581674⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16001_1 : CompactPieceBound false 16001 16121 25827843 41689765 ⟨false,4698116413858037⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16001_2 : CompactPieceBound false 16001 16121 41689765 67293169 ⟨false,7485234467306167⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16001_3 : CompactPieceBound false 16001 16121 67293169 108620716 ⟨false,11744054875410522⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16001_4 : CompactPieceBound false 16001 16121 108620716 175329273 ⟨false,17770890439939731⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16001_5 : CompactPieceBound false 16001 16121 175329273 283006407 ⟨false,24640386785746249⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16001_6 : CompactPieceBound false 16001 16121 283006407 456812663 ⟨false,27303240535327908⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16001_7 : CompactPieceBound false 16001 16121 456812663 737360766 ⟨false,17219993270711313⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16001_8 : CompactPieceBound false 16001 16121 737360766 823072000 ⟨false,1606955983002372⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 23) (by prawitz_kernel_rfl)

private theorem piece16001_9 : CompactPieceBound true 16001 16121 819232000 1105330310 ⟨false,1174475713282404⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16001_10 : CompactPieceBound true 16001 16121 1105330310 1491342019 ⟨false,102611703431616⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16001_11 : CompactPieceBound true 16001 16121 1491342019 2012159642 ⟨false,6168892934044⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16001_12 : CompactPieceBound true 16001 16121 2012159642 2714861117 ⟨false,6106983115788⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16001_13 : CompactPieceBound true 16001 16121 2714861117 3662965291 ⟨false,3098265753662326⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16001_14 : CompactPieceBound true 16001 16121 3662965291 3840000000 ⟨false,1004979852695418⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 16) (by prawitz_kernel_rfl)

private theorem compactPiecesRow16001 : CompactCapOn 16001 16121 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece16001_0 piece16001_1) (CompactPieceBound.join piece16001_2 piece16001_3)) (CompactPieceBound.join (CompactPieceBound.join piece16001_4 piece16001_5) (CompactPieceBound.join piece16001_6 (CompactPieceBound.join piece16001_7 piece16001_8))))
    (CompactPieceBound.join (CompactPieceBound.join piece16001_9 (CompactPieceBound.join piece16001_10 piece16001_11)) (CompactPieceBound.join piece16001_12 (CompactPieceBound.join piece16001_13 piece16001_14))) (by prawitz_kernel_rfl)

private theorem piece16121_0 : CompactPieceBound false 16121 16241 16121000 23438731 ⟨false,2182243136059519⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16121_1 : CompactPieceBound false 16121 16241 23438731 34078190 ⟨false,3159712775397339⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16121_2 : CompactPieceBound false 16121 16241 34078190 49547206 ⟨false,4561067645155009⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16121_3 : CompactPieceBound false 16121 16241 49547206 72038053 ⟨false,6546406554864416⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16121_4 : CompactPieceBound false 16121 16241 72038053 104738150 ⟨false,9293410252544754⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16121_5 : CompactPieceBound false 16121 16241 104738150 152281760 ⟨false,12912710120023082⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16121_6 : CompactPieceBound false 16121 16241 152281760 221406792 ⟨false,17191007566690384⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16121_7 : CompactPieceBound false 16121 16241 221406792 321909673 ⟨false,20984482373685991⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16121_8 : CompactPieceBound false 16121 16241 321909673 468033723 ⟨false,21236644718629242⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16121_9 : CompactPieceBound false 16121 16241 468033723 680487696 ⟨false,14558019383648252⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16121_10 : CompactPieceBound false 16121 16241 680487696 826912000 ⟨false,3473406385715942⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 50) (by prawitz_kernel_rfl)

private theorem piece16121_11 : CompactPieceBound true 16121 16241 823072000 1196688115 ⟨false,1276805197313368⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16121_12 : CompactPieceBound true 16121 16241 1196688115 1739899381 ⟨false,56554787935343⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16121_13 : CompactPieceBound true 16121 16241 1739899381 2529689939 ⟨false,4208897123503⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16121_14 : CompactPieceBound true 16121 16241 2529689939 3677989258 ⟨false,3359891624453697⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece16121_15 : CompactPieceBound true 16121 16241 3677989258 3840000000 ⟨false,892145102417714⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 12) (by prawitz_kernel_rfl)

private theorem compactPiecesRow16121 : CompactCapOn 16121 16241 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece16121_0 piece16121_1) (CompactPieceBound.join piece16121_2 (CompactPieceBound.join piece16121_3 piece16121_4))) (CompactPieceBound.join (CompactPieceBound.join piece16121_5 (CompactPieceBound.join piece16121_6 piece16121_7)) (CompactPieceBound.join piece16121_8 (CompactPieceBound.join piece16121_9 piece16121_10))))
    (CompactPieceBound.join (CompactPieceBound.join piece16121_11 piece16121_12) (CompactPieceBound.join piece16121_13 (CompactPieceBound.join piece16121_14 piece16121_15))) (by prawitz_kernel_rfl)

theorem compactPrawitzRows07 : CompactCapOn 15531 16241 :=
  (CompactCapOn.join (CompactCapOn.join compactPiecesRow15531 (CompactCapOn.join compactPiecesRow15647 compactPiecesRow15764)) (CompactCapOn.join compactPiecesRow15882 (CompactCapOn.join compactPiecesRow16001 compactPiecesRow16121)))

end BerryEsseen
