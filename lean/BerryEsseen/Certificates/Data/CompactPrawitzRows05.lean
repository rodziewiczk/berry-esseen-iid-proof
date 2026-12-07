module

public import BerryEsseen.Certificates.CompactGridPieces
public import BerryEsseen.Certificates.PrawitzQuadrature

@[expose] public section
namespace BerryEsseen

private theorem check12898 : compactSlabCheck 12898 13091 128 518 128 216 = true := by
  prawitz_kernel_rfl

private theorem check13091 : compactSlabCheck 13091 13287 128 518 128 215 = true := by
  prawitz_kernel_rfl

private theorem piece13287_0 : CompactPieceBound false 13287 13486 13287000 28046646 ⟨false,4396315195848308⟩ :=
  compactPieceCheck_sound (rate := 128) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13287_1 : CompactPieceBound false 13287 13486 28046646 59201895 ⟨false,9143322875372270⟩ :=
  compactPieceCheck_sound (rate := 128) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13287_2 : CompactPieceBound false 13287 13486 59201895 124965598 ⟨false,18331026469791765⟩ :=
  compactPieceCheck_sound (rate := 128) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13287_3 : CompactPieceBound false 13287 13486 124965598 263782183 ⟨false,31768463675616670⟩ :=
  compactPieceCheck_sound (rate := 128) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13287_4 : CompactPieceBound false 13287 13486 263782183 556801636 ⟨false,29985331380219494⟩ :=
  compactPieceCheck_sound (rate := 128) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13287_5 : CompactPieceBound false 13287 13486 556801636 738752000 ⟨false,3445854721094292⟩ :=
  compactPieceCheck_sound (rate := 128) (fuel := 37) (by prawitz_kernel_rfl)

private theorem piece13287_6 : CompactPieceBound true 13287 13486 732384000 1182172230 ⟨false,537510453657694⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13287_7 : CompactPieceBound true 13287 13486 1182172230 1908194625 ⟨false,2555299009571⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13287_8 : CompactPieceBound true 13287 13486 1908194625 3080098377 ⟨false,9886277898971⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13287_9 : CompactPieceBound true 13287 13486 3080098377 3840000000 ⟨false,2730471088337864⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 45) (by prawitz_kernel_rfl)

private theorem compactPiecesRow13287 : CompactCapOn 13287 13486 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join piece13287_0 (CompactPieceBound.join piece13287_1 piece13287_2)) (CompactPieceBound.join piece13287_3 (CompactPieceBound.join piece13287_4 piece13287_5)))
    (CompactPieceBound.join (CompactPieceBound.join piece13287_6 piece13287_7) (CompactPieceBound.join piece13287_8 piece13287_9)) (by prawitz_kernel_rfl)

private theorem piece13486_0 : CompactPieceBound false 13486 13688 13486000 24527184 ⟨false,3291717476035734⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13486_1 : CompactPieceBound false 13486 13688 24527184 44608007 ⟨false,5933771904541064⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13486_2 : CompactPieceBound false 13486 13688 44608007 81129393 ⟨false,10544302430758329⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13486_3 : CompactPieceBound false 13486 13688 81129393 147551556 ⟨false,17967085989473798⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13486_4 : CompactPieceBound false 13486 13688 147551556 268354850 ⟨false,26907984005599392⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13486_5 : CompactPieceBound false 13486 13688 268354850 488062178 ⟨false,26459901370956289⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13486_6 : CompactPieceBound false 13486 13688 488062178 745216000 ⟨false,7243522634034530⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 68) (by prawitz_kernel_rfl)

private theorem piece13486_7 : CompactPieceBound true 13486 13688 738752000 1343582728 ⟨false,590334390562779⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13486_8 : CompactPieceBound true 13486 13688 1343582728 2443600266 ⟨false,677591592315⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13486_9 : CompactPieceBound true 13486 13688 2443600266 3840000000 ⟨false,2927568346574637⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 73) (by prawitz_kernel_rfl)

private theorem compactPiecesRow13486 : CompactCapOn 13486 13688 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join piece13486_0 (CompactPieceBound.join piece13486_1 piece13486_2)) (CompactPieceBound.join (CompactPieceBound.join piece13486_3 piece13486_4) (CompactPieceBound.join piece13486_5 piece13486_6)))
    (CompactPieceBound.join piece13486_7 (CompactPieceBound.join piece13486_8 piece13486_9)) (by prawitz_kernel_rfl)

private theorem check13688 : compactSlabCheck 13688 13790 80 323 100 165 = true := by
  prawitz_kernel_rfl

private theorem piece13790_0 : CompactPieceBound false 13790 13996 13790000 25080079 ⟨false,3365546990470445⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13790_1 : CompactPieceBound false 13790 13996 25080079 45613570 ⟨false,6066316068802286⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13790_2 : CompactPieceBound false 13790 13996 45613570 82958223 ⟨false,10778168459169860⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13790_3 : CompactPieceBound false 13790 13996 82958223 150877688 ⟨false,18361524092178256⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13790_4 : CompactPieceBound false 13790 13996 150877688 274404153 ⟨false,27499476752713915⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13790_5 : CompactPieceBound false 13790 13996 274404153 499064162 ⟨false,27094237829422917⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13790_6 : CompactPieceBound false 13790 13996 499064162 755072000 ⟨false,7423718646306791⟩ :=
  compactPieceCheck_sound (rate := 160) (fuel := 67) (by prawitz_kernel_rfl)

private theorem piece13790_7 : CompactPieceBound true 13790 13996 748480000 1088236646 ⟨false,641614354467078⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13790_8 : CompactPieceBound true 13790 13996 1088236646 1582218653 ⟨false,14415501340516⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13790_9 : CompactPieceBound true 13790 13996 1582218653 2300433371 ⟨false,164251805803⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13790_10 : CompactPieceBound true 13790 13996 2300433371 3344666506 ⟨false,234863195969194⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13790_11 : CompactPieceBound true 13790 13996 3344666506 3840000000 ⟨false,2692809215458271⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 36) (by prawitz_kernel_rfl)

private theorem compactPiecesRow13790 : CompactCapOn 13790 13996 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join piece13790_0 (CompactPieceBound.join piece13790_1 piece13790_2)) (CompactPieceBound.join (CompactPieceBound.join piece13790_3 piece13790_4) (CompactPieceBound.join piece13790_5 piece13790_6)))
    (CompactPieceBound.join (CompactPieceBound.join piece13790_7 piece13790_8) (CompactPieceBound.join piece13790_9 (CompactPieceBound.join piece13790_10 piece13790_11))) (by prawitz_kernel_rfl)

private theorem piece13996_0 : CompactPieceBound false 13996 14205 13996000 22591482 ⟨false,2563824848544955⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13996_1 : CompactPieceBound false 13996 14205 22591482 36465814 ⟨false,4114415447989852⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13996_2 : CompactPieceBound false 13996 14205 36465814 58860970 ⟨false,6560822407104370⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13996_3 : CompactPieceBound false 13996 14205 58860970 95009947 ⟨false,10309022226094036⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13996_4 : CompactPieceBound false 13996 14205 95009947 153359540 ⟨false,15639171318487852⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13996_5 : CompactPieceBound false 13996 14205 153359540 247544122 ⟨false,21761243387951374⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13996_6 : CompactPieceBound false 13996 14205 247544122 399571475 ⟨false,24157722908898646⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13996_7 : CompactPieceBound false 13996 14205 399571475 644965322 ⟨false,15046964350287290⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13996_8 : CompactPieceBound false 13996 14205 644965322 761760000 ⟨false,1794300908324317⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 34) (by prawitz_kernel_rfl)

private theorem piece13996_9 : CompactPieceBound true 13996 14205 755072000 1097820945 ⟨false,692946716916089⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13996_10 : CompactPieceBound true 13996 14205 1097820945 1596153546 ⟨false,16735563573616⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13996_11 : CompactPieceBound true 13996 14205 1596153546 2320693721 ⟨false,226464445734⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13996_12 : CompactPieceBound true 13996 14205 2320693721 3374123615 ⟨false,339501684257110⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece13996_13 : CompactPieceBound true 13996 14205 3374123615 3840000000 ⟨false,2699979917091755⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 34) (by prawitz_kernel_rfl)

private theorem compactPiecesRow13996 : CompactCapOn 13996 14205 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece13996_0 piece13996_1) (CompactPieceBound.join piece13996_2 piece13996_3)) (CompactPieceBound.join (CompactPieceBound.join piece13996_4 piece13996_5) (CompactPieceBound.join piece13996_6 (CompactPieceBound.join piece13996_7 piece13996_8))))
    (CompactPieceBound.join (CompactPieceBound.join piece13996_9 piece13996_10) (CompactPieceBound.join piece13996_11 (CompactPieceBound.join piece13996_12 piece13996_13))) (by prawitz_kernel_rfl)

private theorem piece14205_0 : CompactPieceBound false 14205 14418 14205000 20653003 ⟨false,1924133847557958⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14205_1 : CompactPieceBound false 14205 14418 20653003 30027935 ⟨false,2786887211420358⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14205_2 : CompactPieceBound false 14205 14418 30027935 43658419 ⟨false,4024880903992629⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14205_3 : CompactPieceBound false 14205 14418 43658419 63476178 ⟨false,5781271504920660⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14205_4 : CompactPieceBound false 14205 14418 63476178 92289789 ⟨false,8217079455641395⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14205_5 : CompactPieceBound false 14205 14418 92289789 134182731 ⟨false,11438424172951422⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14205_6 : CompactPieceBound false 14205 14418 134182731 195092094 ⟨false,15269000762439753⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14205_7 : CompactPieceBound false 14205 14418 195092094 283649977 ⟨false,18690243445742844⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14205_8 : CompactPieceBound false 14205 14418 283649977 412406845 ⟨false,18936479266254974⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14205_9 : CompactPieceBound false 14205 14418 412406845 599610170 ⟨false,12867876969361624⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14205_10 : CompactPieceBound false 14205 14418 599610170 768576000 ⟨false,3418396819594412⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 64) (by prawitz_kernel_rfl)

private theorem piece14205_11 : CompactPieceBound true 14205 14418 761760000 1107544824 ⟨false,747932743048890⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14205_12 : CompactPieceBound true 14205 14418 1107544824 1610291372 ⟨false,19408625786594⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14205_13 : CompactPieceBound true 14205 14418 1610291372 2341249113 ⟨false,312564833137⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14205_14 : CompactPieceBound true 14205 14418 2341249113 3404009696 ⟨false,478853354203910⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece14205_15 : CompactPieceBound true 14205 14418 3404009696 3840000000 ⟨false,2676752929983312⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 31) (by prawitz_kernel_rfl)

private theorem compactPiecesRow14205 : CompactCapOn 14205 14418 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece14205_0 piece14205_1) (CompactPieceBound.join piece14205_2 (CompactPieceBound.join piece14205_3 piece14205_4))) (CompactPieceBound.join (CompactPieceBound.join piece14205_5 (CompactPieceBound.join piece14205_6 piece14205_7)) (CompactPieceBound.join piece14205_8 (CompactPieceBound.join piece14205_9 piece14205_10))))
    (CompactPieceBound.join (CompactPieceBound.join piece14205_11 piece14205_12) (CompactPieceBound.join piece14205_13 (CompactPieceBound.join piece14205_14 piece14205_15))) (by prawitz_kernel_rfl)

theorem compactPrawitzRows05 : CompactCapOn 12898 14418 :=
  (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check12898) (compactSlabCheck_sound check13091)) (CompactCapOn.join compactPiecesRow13287 compactPiecesRow13486)) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check13688) compactPiecesRow13790) (CompactCapOn.join compactPiecesRow13996 compactPiecesRow14205)))

end BerryEsseen
