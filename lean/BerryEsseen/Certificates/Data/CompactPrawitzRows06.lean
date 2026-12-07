module

public import BerryEsseen.Certificates.CompactGridPieces
public import BerryEsseen.Certificates.PrawitzQuadrature

@[expose] public section
namespace BerryEsseen

private theorem piece14418_0 : CompactPieceBound false 14418 14634 14418000 20962692 ⟨false,1952854198935244⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14418_1 : CompactPieceBound false 14418 14634 20962692 30478207 ⟨false,2828400276256321⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14418_2 : CompactPieceBound false 14418 14634 30478207 44313093 ⟨false,4084657381862337⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14418_3 : CompactPieceBound false 14418 14634 44313093 64428027 ⟨false,5866767912983698⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14418_4 : CompactPieceBound false 14418 14634 64428027 93673711 ⟨false,8337901650044239⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14418_5 : CompactPieceBound false 14418 14634 93673711 136194855 ⟨false,11605443014993719⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14418_6 : CompactPieceBound false 14418 14634 136194855 198017579 ⟨false,15490777924786383⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14418_7 : CompactPieceBound false 14418 14634 198017579 287903422 ⟨false,18964614431952451⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14418_8 : CompactPieceBound false 14418 14634 287903422 418591048 ⟨false,19229704856156356⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14418_9 : CompactPieceBound false 14418 14634 418591048 608601558 ⟨false,13102271474479390⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14418_10 : CompactPieceBound false 14418 14634 608601558 775488000 ⟨false,3459038066766399⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 63) (by prawitz_kernel_rfl)

private theorem piece14418_11 : CompactPieceBound true 14418 14634 768576000 976758953 ⟨false,726997557784381⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14418_12 : CompactPieceBound true 14418 14634 976758953 1241332104 ⟨false,87615912839289⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14418_13 : CompactPieceBound true 14418 14634 1241332104 1577569779 ⟨false,6289908691854⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14418_14 : CompactPieceBound true 14418 14634 1577569779 2004883634 ⟨false,425178850882⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14418_15 : CompactPieceBound true 14418 14634 2004883634 2547943337 ⟨false,270895988018⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14418_16 : CompactPieceBound true 14418 14634 2547943337 3238100789 ⟨false,127410294474174⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14418_17 : CompactPieceBound true 14418 14634 3238100789 3840000000 ⟨false,3043528192770873⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 69) (by prawitz_kernel_rfl)

private theorem compactPiecesRow14418 : CompactCapOn 14418 14634 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece14418_0 piece14418_1) (CompactPieceBound.join piece14418_2 (CompactPieceBound.join piece14418_3 piece14418_4))) (CompactPieceBound.join (CompactPieceBound.join piece14418_5 (CompactPieceBound.join piece14418_6 piece14418_7)) (CompactPieceBound.join piece14418_8 (CompactPieceBound.join piece14418_9 piece14418_10))))
    (CompactPieceBound.join (CompactPieceBound.join piece14418_11 (CompactPieceBound.join piece14418_12 piece14418_13)) (CompactPieceBound.join (CompactPieceBound.join piece14418_14 piece14418_15) (CompactPieceBound.join piece14418_16 piece14418_17))) (by prawitz_kernel_rfl)

private theorem check14634 : compactSlabCheck 14634 14743 100 400 128 206 = true := by
  prawitz_kernel_rfl

private theorem check14743 : compactSlabCheck 14743 14853 100 400 160 257 = true := by
  prawitz_kernel_rfl

private theorem check14853 : compactSlabCheck 14853 14964 128 510 128 205 = true := by
  prawitz_kernel_rfl

private theorem check14964 : compactSlabCheck 14964 15076 128 510 128 204 = true := by
  prawitz_kernel_rfl

private theorem check15076 : compactSlabCheck 15076 15189 128 510 160 254 = true := by
  prawitz_kernel_rfl

private theorem check15189 : compactSlabCheck 15189 15302 128 509 160 254 = true := by
  prawitz_kernel_rfl

private theorem piece15302_0 : CompactPieceBound false 15302 15416 15302000 32299985 ⟨false,5058575869731359⟩ :=
  compactPieceCheck_sound (rate := 128) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15302_1 : CompactPieceBound false 15302 15416 32299985 68179987 ⟨false,10508957190193541⟩ :=
  compactPieceCheck_sound (rate := 128) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15302_2 : CompactPieceBound false 15302 15416 68179987 143916901 ⟨false,21013209038454011⟩ :=
  compactPieceCheck_sound (rate := 128) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15302_3 : CompactPieceBound false 15302 15416 143916901 303785321 ⟨false,36236262456311547⟩ :=
  compactPieceCheck_sound (rate := 128) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15302_4 : CompactPieceBound false 15302 15416 303785321 641241821 ⟨false,34253363982289849⟩ :=
  compactPieceCheck_sound (rate := 128) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15302_5 : CompactPieceBound false 15302 15416 641241821 800512000 ⟨false,3619749388192009⟩ :=
  compactPieceCheck_sound (rate := 128) (fuel := 29) (by prawitz_kernel_rfl)

private theorem piece15302_6 : CompactPieceBound true 15302 15416 796864000 1286252157 ⟨false,1034000074126324⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15302_7 : CompactPieceBound true 15302 15416 1286252157 2076194476 ⟨false,12282633580737⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15302_8 : CompactPieceBound true 15302 15416 2076194476 3351274116 ⟨false,524077089407830⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15302_9 : CompactPieceBound true 15302 15416 3351274116 3840000000 ⟨false,3294258608065278⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 28) (by prawitz_kernel_rfl)

private theorem compactPiecesRow15302 : CompactCapOn 15302 15416 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join piece15302_0 (CompactPieceBound.join piece15302_1 piece15302_2)) (CompactPieceBound.join piece15302_3 (CompactPieceBound.join piece15302_4 piece15302_5)))
    (CompactPieceBound.join (CompactPieceBound.join piece15302_6 piece15302_7) (CompactPieceBound.join piece15302_8 piece15302_9)) (by prawitz_kernel_rfl)

private theorem piece15416_0 : CompactPieceBound false 15416 15531 15416000 28037313 ⟨false,3759941046015201⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15416_1 : CompactPieceBound false 15416 15531 28037313 50991944 ⟨false,6773084627701188⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15416_2 : CompactPieceBound false 15416 15531 50991944 92739991 ⟨false,12018859819491884⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15416_3 : CompactPieceBound false 15416 15531 92739991 168667978 ⟨false,20422296594836966⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15416_4 : CompactPieceBound false 15416 15531 168667978 306759706 ⟨false,30453357335384676⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15416_5 : CompactPieceBound false 15416 15531 306759706 557909843 ⟨false,29930367239560444⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15416_6 : CompactPieceBound false 15416 15531 557909843 804192000 ⟨false,7944937644286350⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 59) (by prawitz_kernel_rfl)

private theorem piece15416_7 : CompactPieceBound true 15416 15531 800512000 1455906858 ⟨false,1089468762618160⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15416_8 : CompactPieceBound true 15416 15531 1455906858 2647886376 ⟨false,6085192075959⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece15416_9 : CompactPieceBound true 15416 15531 2647886376 3840000000 ⟨false,3988790921401433⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 60) (by prawitz_kernel_rfl)

private theorem compactPiecesRow15416 : CompactCapOn 15416 15531 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join piece15416_0 (CompactPieceBound.join piece15416_1 piece15416_2)) (CompactPieceBound.join (CompactPieceBound.join piece15416_3 piece15416_4) (CompactPieceBound.join piece15416_5 piece15416_6)))
    (CompactPieceBound.join piece15416_7 (CompactPieceBound.join piece15416_8 piece15416_9)) (by prawitz_kernel_rfl)

theorem compactPrawitzRows06 : CompactCapOn 14418 15531 :=
  (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join compactPiecesRow14418 (compactSlabCheck_sound check14634)) (CompactCapOn.join (compactSlabCheck_sound check14743) (compactSlabCheck_sound check14853))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check14964) (compactSlabCheck_sound check15076)) (CompactCapOn.join (compactSlabCheck_sound check15189) (CompactCapOn.join compactPiecesRow15302 compactPiecesRow15416))))

end BerryEsseen
