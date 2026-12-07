module

public import BerryEsseen.Certificates.CompactGridPieces
public import BerryEsseen.Certificates.PrawitzQuadrature

@[expose] public section
namespace BerryEsseen

private theorem piece17045_0 : CompactPieceBound false 17045 17108 17045000 27513007 ⟨false,3118904040523367⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17045_1 : CompactPieceBound false 17045 17108 27513007 44409857 ⟨false,5001482747713143⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17045_2 : CompactPieceBound false 17045 17108 44409857 71683781 ⟨false,7965052438427252⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17045_3 : CompactPieceBound false 17045 17108 71683781 115707796 ⟨false,12487200332826863⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17045_4 : CompactPieceBound false 17045 17108 115707796 186768834 ⟨false,18870469956056834⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17045_5 : CompactPieceBound false 17045 17108 186768834 301471489 ⟨false,26117788752067718⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17045_6 : CompactPieceBound false 17045 17108 301471489 486617947 ⟨false,28920149005376107⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17045_7 : CompactPieceBound false 17045 17108 486617947 785470754 ⟨false,18376469758490353⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17045_8 : CompactPieceBound false 17045 17108 785470754 854656000 ⟨false,1420162718729312⟩ :=
  compactPieceCheck_sound (rate := 200) (fuel := 17) (by prawitz_kernel_rfl)

private theorem piece17045_9 : CompactPieceBound true 17045 17108 852640000 1083593236 ⟨false,1379218060439311⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17045_10 : CompactPieceBound true 17045 17108 1083593236 1377104423 ⟨false,241085389191615⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17045_11 : CompactPieceBound true 17045 17108 1377104423 1750118528 ⟨false,31650838386744⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17045_12 : CompactPieceBound true 17045 17108 1750118528 2224170395 ⟨false,6175560660673⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17045_13 : CompactPieceBound true 17045 17108 2224170395 2826627962 ⟨false,30153236259766⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17045_14 : CompactPieceBound true 17045 17108 2826627962 3592272291 ⟨false,2964708806022015⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17045_15 : CompactPieceBound true 17045 17108 3592272291 3840000000 ⟨false,1724687527417958⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 27) (by prawitz_kernel_rfl)

private theorem compactPiecesRow17045 : CompactCapOn 17045 17108 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece17045_0 piece17045_1) (CompactPieceBound.join piece17045_2 piece17045_3)) (CompactPieceBound.join (CompactPieceBound.join piece17045_4 piece17045_5) (CompactPieceBound.join piece17045_6 (CompactPieceBound.join piece17045_7 piece17045_8))))
    (CompactPieceBound.join (CompactPieceBound.join piece17045_9 (CompactPieceBound.join piece17045_10 piece17045_11)) (CompactPieceBound.join (CompactPieceBound.join piece17045_12 piece17045_13) (CompactPieceBound.join piece17045_14 piece17045_15))) (by prawitz_kernel_rfl)

private theorem piece17108_0 : CompactPieceBound false 17108 17172 17108000 24873764 ⟨false,2315075896582671⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17108_1 : CompactPieceBound false 17108 17172 24873764 36164627 ⟨false,3351489439103302⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17108_2 : CompactPieceBound false 17108 17172 36164627 52580737 ⟨false,4836674527564466⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17108_3 : CompactPieceBound false 17108 17172 52580737 76448589 ⟨false,6939256668101705⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17108_4 : CompactPieceBound false 17108 17172 76448589 111150751 ⟨false,9845087051281720⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17108_5 : CompactPieceBound false 17108 17172 111150751 161605229 ⟨false,13666406176814110⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17108_6 : CompactPieceBound false 17108 17172 161605229 234962461 ⟨false,18170192600746531⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17108_7 : CompactPieceBound false 17108 17172 234962461 341618663 ⟨false,22150941609039875⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17108_8 : CompactPieceBound false 17108 17172 341618663 496689185 ⟨false,22412632521282715⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17108_9 : CompactPieceBound false 17108 17172 496689185 722150707 ⟨false,15448544480613311⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17108_10 : CompactPieceBound false 17108 17172 722150707 856704000 ⟨false,3433550827259737⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 44) (by prawitz_kernel_rfl)

private theorem piece17108_11 : CompactPieceBound true 17108 17172 854656000 1242609005 ⟨false,1605309872003856⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17108_12 : CompactPieceBound true 17108 17172 1242609005 1806665085 ⟨false,90348433337988⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17108_13 : CompactPieceBound true 17108 17172 1806665085 2626762527 ⟨false,14820658855113⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17108_14 : CompactPieceBound true 17108 17172 2626762527 3819125908 ⟨false,4858325509415518⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17108_15 : CompactPieceBound true 17108 17172 3819125908 3840000000 ⟨false,25986128394164⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 2) (by prawitz_kernel_rfl)

private theorem compactPiecesRow17108 : CompactCapOn 17108 17172 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece17108_0 piece17108_1) (CompactPieceBound.join piece17108_2 (CompactPieceBound.join piece17108_3 piece17108_4))) (CompactPieceBound.join (CompactPieceBound.join piece17108_5 (CompactPieceBound.join piece17108_6 piece17108_7)) (CompactPieceBound.join piece17108_8 (CompactPieceBound.join piece17108_9 piece17108_10))))
    (CompactPieceBound.join (CompactPieceBound.join piece17108_11 piece17108_12) (CompactPieceBound.join piece17108_13 (CompactPieceBound.join piece17108_14 piece17108_15))) (by prawitz_kernel_rfl)

private theorem piece17172_0 : CompactPieceBound false 17172 17236 17172000 24966809 ⟨false,2323687129244527⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17172_1 : CompactPieceBound false 17172 17236 24966809 36299905 ⟨false,3363925791700234⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17172_2 : CompactPieceBound false 17172 17236 36299905 52777424 ⟨false,4854559002175244⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17172_3 : CompactPieceBound false 17172 17236 52777424 76734572 ⟨false,6964788072890987⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17172_4 : CompactPieceBound false 17172 17236 76734572 111566554 ⟨false,9881053386556153⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17172_5 : CompactPieceBound false 17172 17236 111566554 162209779 ⟨false,13715903072758428⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17172_6 : CompactPieceBound false 17172 17236 162209779 235841430 ⟨false,18235559444196897⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17172_7 : CompactPieceBound false 17172 17236 235841430 342896620 ⟨false,22231698381378552⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17172_8 : CompactPieceBound false 17172 17236 342896620 498547246 ⟨false,22500149934131948⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17172_9 : CompactPieceBound false 17172 17236 498547246 724852192 ⟨false,15522286571782790⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17172_10 : CompactPieceBound false 17172 17236 724852192 858752000 ⟨false,3436802373934386⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 44) (by prawitz_kernel_rfl)

private theorem piece17172_11 : CompactPieceBound true 17172 17236 856704000 1155888567 ⟨false,1539900848709848⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17172_12 : CompactPieceBound true 17172 17236 1155888567 1559556611 ⟨false,165705078829643⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17172_13 : CompactPieceBound true 17172 17236 1559556611 2104196652 ⟨false,14978017159945⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17172_14 : CompactPieceBound true 17172 17236 2104196652 2839039985 ⟨false,38262431915817⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17172_15 : CompactPieceBound true 17172 17236 2839039985 3830510830 ⟨false,4824441760620204⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17172_16 : CompactPieceBound true 17172 17236 3830510830 3840000000 ⟨false,6783898747354⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 1) (by prawitz_kernel_rfl)

private theorem compactPiecesRow17172 : CompactCapOn 17172 17236 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece17172_0 piece17172_1) (CompactPieceBound.join piece17172_2 (CompactPieceBound.join piece17172_3 piece17172_4))) (CompactPieceBound.join (CompactPieceBound.join piece17172_5 (CompactPieceBound.join piece17172_6 piece17172_7)) (CompactPieceBound.join piece17172_8 (CompactPieceBound.join piece17172_9 piece17172_10))))
    (CompactPieceBound.join (CompactPieceBound.join piece17172_11 (CompactPieceBound.join piece17172_12 piece17172_13)) (CompactPieceBound.join piece17172_14 (CompactPieceBound.join piece17172_15 piece17172_16))) (by prawitz_kernel_rfl)

private theorem piece17236_0 : CompactPieceBound false 17236 17300 17236000 25059860 ⟨false,2332299796383308⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17236_1 : CompactPieceBound false 17236 17300 25059860 36435197 ⟨false,3376363766514150⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17236_2 : CompactPieceBound false 17236 17300 36435197 52974128 ⟨false,4872442786184421⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17236_3 : CompactPieceBound false 17236 17300 52974128 77020554 ⟨false,6990311069743945⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17236_4 : CompactPieceBound false 17236 17300 77020554 111982353 ⟨false,9917012677571262⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17236_5 : CompactPieceBound false 17236 17300 111982353 162814326 ⟨false,13765388852752807⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17236_6 : CompactPieceBound false 17236 17300 162814326 236720401 ⟨false,18300910283704665⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17236_7 : CompactPieceBound false 17236 17300 236720401 344174573 ⟨false,22312447317315304⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17236_8 : CompactPieceBound false 17236 17300 344174573 500405302 ⟨false,22587722958882490⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17236_9 : CompactPieceBound false 17236 17300 500405302 727553679 ⟨false,15596213210326463⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17236_10 : CompactPieceBound false 17236 17300 727553679 860800000 ⟨false,3440227304035621⟩ :=
  compactPieceCheck_sound (rate := 256) (fuel := 44) (by prawitz_kernel_rfl)

private theorem piece17236_11 : CompactPieceBound true 17236 17300 858752000 1091360787 ⟨false,1442952116931203⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17236_12 : CompactPieceBound true 17236 17300 1091360787 1386975951 ⟨false,258820821817264⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17236_13 : CompactPieceBound true 17236 17300 1386975951 1762663945 ⟨false,35422976401955⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17236_14 : CompactPieceBound true 17236 17300 1762663945 2240113977 ⟨false,7435152282318⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17236_15 : CompactPieceBound true 17236 17300 2240113977 2846890163 ⟨false,40104706150934⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17236_16 : CompactPieceBound true 17236 17300 2846890163 3618022884 ⟨false,3344161793027396⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17236_17 : CompactPieceBound true 17236 17300 3618022884 3840000000 ⟨false,1472053767787940⟩ :=
  compactPieceCheck_sound (rate := 400) (fuel := 24) (by prawitz_kernel_rfl)

private theorem compactPiecesRow17236 : CompactCapOn 17236 17300 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece17236_0 piece17236_1) (CompactPieceBound.join piece17236_2 (CompactPieceBound.join piece17236_3 piece17236_4))) (CompactPieceBound.join (CompactPieceBound.join piece17236_5 (CompactPieceBound.join piece17236_6 piece17236_7)) (CompactPieceBound.join piece17236_8 (CompactPieceBound.join piece17236_9 piece17236_10))))
    (CompactPieceBound.join (CompactPieceBound.join piece17236_11 (CompactPieceBound.join piece17236_12 piece17236_13)) (CompactPieceBound.join (CompactPieceBound.join piece17236_14 piece17236_15) (CompactPieceBound.join piece17236_16 piece17236_17))) (by prawitz_kernel_rfl)

private theorem piece17300_0 : CompactPieceBound false 17300 17364 17300000 23341578 ⟨false,1801634691974625⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17300_1 : CompactPieceBound false 17300 17364 23341578 31493049 ⟨false,2423340863892800⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17300_2 : CompactPieceBound false 17300 17364 31493049 42491233 ⟨false,3254211122595583⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17300_3 : CompactPieceBound false 17300 17364 42491233 57330287 ⟨false,4358239373651628⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17300_4 : CompactPieceBound false 17300 17364 57330287 77351548 ⟨false,5810901037216558⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17300_5 : CompactPieceBound false 17300 17364 77351548 104364781 ⟨false,7689940343727903⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17300_6 : CompactPieceBound false 17300 17364 104364781 140811781 ⟨false,10047519789512978⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17300_7 : CompactPieceBound false 17300 17364 140811781 189987078 ⟨false,12842523969285237⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17300_8 : CompactPieceBound false 17300 17364 189987078 256335734 ⟨false,15801496384418503⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17300_9 : CompactPieceBound false 17300 17364 256335734 345855175 ⟨false,18177009510182470⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17300_10 : CompactPieceBound false 17300 17364 345855175 466637263 ⟨false,18421443538433112⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17300_11 : CompactPieceBound false 17300 17364 466637263 629599783 ⟨false,14862183362134769⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17300_12 : CompactPieceBound false 17300 17364 629599783 849473299 ⟨false,8100292436362195⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17300_13 : CompactPieceBound false 17300 17364 849473299 862848000 ⟨false,236404354298255⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 6) (by prawitz_kernel_rfl)

private theorem piece17300_14 : CompactPieceBound true 17300 17364 860800000 1161415003 ⟨false,1587561960740028⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17300_15 : CompactPieceBound true 17300 17364 1161415003 1567013036 ⟨false,174807430249947⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17300_16 : CompactPieceBound true 17300 17364 1567013036 2114257065 ⟨false,16521635366985⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17300_17 : CompactPieceBound true 17300 17364 2114257065 2852613766 ⟨false,46069523531687⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem piece17300_18 : CompactPieceBound true 17300 17364 2852613766 3840000000 ⟨false,4915909811982445⟩ :=
  compactPieceCheck_sound (rate := 320) (fuel := 96) (by prawitz_kernel_rfl)

private theorem compactPiecesRow17300 : CompactCapOn 17300 17364 :=
  compactCapOn_of_pieces (CompactPieceBound.join (CompactPieceBound.join (CompactPieceBound.join piece17300_0 (CompactPieceBound.join piece17300_1 piece17300_2)) (CompactPieceBound.join (CompactPieceBound.join piece17300_3 piece17300_4) (CompactPieceBound.join piece17300_5 piece17300_6))) (CompactPieceBound.join (CompactPieceBound.join piece17300_7 (CompactPieceBound.join piece17300_8 piece17300_9)) (CompactPieceBound.join (CompactPieceBound.join piece17300_10 piece17300_11) (CompactPieceBound.join piece17300_12 piece17300_13))))
    (CompactPieceBound.join (CompactPieceBound.join piece17300_14 piece17300_15) (CompactPieceBound.join piece17300_16 (CompactPieceBound.join piece17300_17 piece17300_18))) (by prawitz_kernel_rfl)

theorem compactPrawitzRows10 : CompactCapOn 17045 17364 :=
  (CompactCapOn.join (CompactCapOn.join compactPiecesRow17045 compactPiecesRow17108) (CompactCapOn.join compactPiecesRow17172 (CompactCapOn.join compactPiecesRow17236 compactPiecesRow17300)))

end BerryEsseen
