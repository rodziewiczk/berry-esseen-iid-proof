module

public import BerryEsseen.Certificates.CompactGridPieces
public import BerryEsseen.Certificates.PrawitzQuadrature

@[expose] public section
namespace BerryEsseen

private theorem check7460 : compactSlabCheck 7460 7683 80 347 100 197 = true := by
  prawitz_kernel_rfl

private theorem check7683 : compactSlabCheck 7683 7913 100 432 80 156 = true := by
  prawitz_kernel_rfl

private theorem check7913 : compactSlabCheck 7913 8150 100 430 80 155 = true := by
  prawitz_kernel_rfl

private theorem check8150 : compactSlabCheck 8150 8394 100 428 100 193 = true := by
  prawitz_kernel_rfl

private theorem check8394 : compactSlabCheck 8394 8645 100 427 128 244 = true := by
  prawitz_kernel_rfl

private theorem check8645 : compactSlabCheck 8645 8904 100 425 160 303 = true := by
  prawitz_kernel_rfl

private theorem check8904 : compactSlabCheck 8904 9171 128 542 128 241 = true := by
  prawitz_kernel_rfl

private theorem piece9171_0 : CompactPieceBound false 9171 9446 9171000 19358430 ⟨false,3039866576049873⟩ :=
  compactPieceCheck_sound (rate := 128) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece9171_1 : CompactPieceBound false 9171 9446 19358430 40862461 ⟨false,6336448097358955⟩ :=
  compactPieceCheck_sound (rate := 128) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece9171_2 : CompactPieceBound false 9171 9446 40862461 86253999 ⟨false,12771175834149180⟩ :=
  compactPieceCheck_sound (rate := 128) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece9171_3 : CompactPieceBound false 9171 9446 86253999 182068238 ⟨false,22356401750378800⟩ :=
  compactPieceCheck_sound (rate := 128) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece9171_4 : CompactPieceBound false 9171 9446 182068238 384316660 ⟨false,21095852642941167⟩ :=
  compactPieceCheck_sound (rate := 128) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece9171_5 : CompactPieceBound false 9171 9446 384316660 609472000 ⟨false,2551975973411083⟩ :=
  compactPieceCheck_sound (rate := 128) (fuel := 60) (by prawitz_kernel_rfl)

private theorem piece9171_6 : CompactPieceBound true 9171 9446 600672000 1092453917 ⟨false,52531529838230⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece9171_7 : CompactPieceBound true 9171 9446 1092453917 1986867363 ⟨false,671229010⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece9171_8 : CompactPieceBound true 9171 9446 1986867363 3613554698 ⟨false,271726514087991⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece9171_9 : CompactPieceBound true 9171 9446 3613554698 3840000000 ⟨false,890044826804503⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 10) (by prawitz_kernel_rfl)

private theorem compactPiecesRow9171 : CompactCapOn 9171 9446 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join piece9171_0 (CompactPieceBound.join piece9171_1 piece9171_2)) (CompactPieceBound.join piece9171_3 (CompactPieceBound.join piece9171_4 piece9171_5)))
    (CompactPieceBound.join (CompactPieceBound.join piece9171_6 piece9171_7) (CompactPieceBound.join piece9171_8 piece9171_9)) (by prawitz_kernel_rfl)

private theorem piece9446_0 : CompactPieceBound false 9446 9729 9446000 17179564 ⟨false,2309266931050686⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece9446_1 : CompactPieceBound false 9446 9729 17179564 31244744 ⟨false,4168755940620417⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece9446_2 : CompactPieceBound false 9446 9729 31244744 56825366 ⟨false,7429172955552812⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece9446_3 : CompactPieceBound false 9446 9729 56825366 103349347 ⟨false,12730901037066546⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece9446_4 : CompactPieceBound false 9446 9729 103349347 187963423 ⟨false,19232910146006889⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece9446_5 : CompactPieceBound false 9446 9729 187963423 341852713 ⟨false,18954568809917110⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece9446_6 : CompactPieceBound false 9446 9729 341852713 618528000 ⟨false,5263309724954637⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece9446_7 : CompactPieceBound true 9446 9729 609472000 1108458645 ⟨false,66904453691323⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece9446_8 : CompactPieceBound true 9446 9729 1108458645 2015975484 ⟨false,1316394581⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece9446_9 : CompactPieceBound true 9446 9729 2015975484 3666494205 ⟨false,536440592120349⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece9446_10 : CompactPieceBound true 9446 9729 3666494205 3840000000 ⟨false,715081894179994⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 8) (by prawitz_kernel_rfl)

private theorem compactPiecesRow9446 : CompactCapOn 9446 9729 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join piece9446_0 (CompactPieceBound.join piece9446_1 piece9446_2)) (CompactPieceBound.join (CompactPieceBound.join piece9446_3 piece9446_4) (CompactPieceBound.join piece9446_5 piece9446_6)))
    (CompactPieceBound.join (CompactPieceBound.join piece9446_7 piece9446_8) (CompactPieceBound.join piece9446_9 piece9446_10)) (by prawitz_kernel_rfl)

private theorem check9729 : compactSlabCheck 9729 9874 50 211 80 147 = true := by
  prawitz_kernel_rfl

private theorem check9874 : compactSlabCheck 9874 10022 50 210 80 147 = true := by
  prawitz_kernel_rfl

private theorem check10022 : compactSlabCheck 10022 10172 64 268 50 92 = true := by
  prawitz_kernel_rfl

private theorem check10172 : compactSlabCheck 10172 10324 64 267 64 117 = true := by
  prawitz_kernel_rfl

theorem compactPrawitzRows03 : CompactCapOn 7460 10324 :=
  (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check7460) (CompactCapOn.join (compactSlabCheck_sound check7683) (compactSlabCheck_sound check7913))) (CompactCapOn.join (compactSlabCheck_sound check8150) (CompactCapOn.join (compactSlabCheck_sound check8394) (compactSlabCheck_sound check8645)))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check8904) (CompactCapOn.join compactPiecesRow9171 compactPiecesRow9446)) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check9729) (compactSlabCheck_sound check9874)) (CompactCapOn.join (compactSlabCheck_sound check10022) (compactSlabCheck_sound check10172)))))

end BerryEsseen
