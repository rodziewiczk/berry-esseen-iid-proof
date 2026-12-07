module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN10To14AData

/-!
# Bounded-Support Prawitz Upper-Tail Cover `10 ≤ n ≤ 14` on `[15/8, 21/5]` (`R = 2r + 5/2`) — Kernel Verification (Slice 04)
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN10To14ASl04_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14ASl04_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14ASl04_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AStrip08_dbase :
    computeStripDBaseHi supTailN10To14AStrip08.rhoLo supTailN10To14AStrip08.rhoHi supTailN10To14AStrip08.R
      supTailN10To14AStrip08.bRhoHiHi supTailN10To14AStrip08.bRhoLoHi supTailN10To14AStrip08.sRhoLo = some ⟨false, 5267448434401316519⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AStrip08_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip08 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS08G0_head :
    checkSupportHGroupHeader ⟨213, 64⟩ supTailN10To14AS08G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS08G0B0_bds :
    computeSubcellBounds ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ ⟨129941333, 250000000⟩ ⟨false, 5267448434401316519⟩
      ⟨15023, 50000⟩ ⟨65023, 100000⟩ supTailN10To14AS08G0B0 =
      some (⟨⟨false, 4586731032460172702⟩, ⟨false, 4586731032460172702⟩⟩, ⟨⟨false, 27921866870899883565⟩, ⟨false, 27921866870899883565⟩⟩, ⟨⟨false, 346076932110687060⟩, ⟨false, 346076932110687060⟩⟩, ⟨⟨false, 631664101622670148⟩, ⟨false, 631664101622670148⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS08G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G0B0.c
      ⟨⟨false, 4586731032460172702⟩, ⟨false, 4586731032460172702⟩⟩ ⟨⟨false, 27921866870899883565⟩, ⟨false, 27921866870899883565⟩⟩ ⟨⟨false, 346076932110687060⟩, ⟨false, 346076932110687060⟩⟩ ⟨⟨false, 631664101622670148⟩, ⟨false, 631664101622670148⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS08G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 74955543499379291⟩, ⟨false, 238942546187754046⟩), (⟨false, 77545557431810711⟩, ⟨false, 232021820806157034⟩), (⟨false, 79668352102016310⟩, ⟨false, 225570868167074438⟩), (⟨false, 81390456511525190⟩, ⟨false, 219545423350585481⟩), (⟨false, 82769652755473938⟩, ⟨false, 213908184875379442⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS08G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G0B0.c
      ⟨⟨false, 4586731032460172702⟩, ⟨false, 4586731032460172702⟩⟩ ⟨⟨false, 27921866870899883565⟩, ⟨false, 27921866870899883565⟩⟩ ⟨⟨false, 346076932110687060⟩, ⟨false, 346076932110687060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS08G0B0.highPanels =
      [some ⟨⟨9, 25⟩, ⟨1701, 2048⟩, [⟨false, 84419570520156500⟩, ⟨false, 75748180436459289⟩, ⟨false, 68009898719853501⟩, ⟨false, 61101147121373695⟩, ⟨false, 54930182152461313⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS08G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G0B0.c
      ⟨⟨false, 4586731032460172702⟩, ⟨false, 4586731032460172702⟩⟩ ⟨⟨false, 27921866870899883565⟩, ⟨false, 27921866870899883565⟩⟩ ⟨⟨false, 346076932110687060⟩, ⟨false, 346076932110687060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS08G0B0.highPanels =
      [some ⟨⟨1701, 2048⟩, ⟨1023, 1024⟩, [⟨false, 13016297740365250⟩, ⟨false, 12706676134384042⟩, ⟨false, 12406035678800375⟩, ⟨false, 12114090203533945⟩, ⟨false, 11830563124312016⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS08G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ ⟨129941333, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨15023, 50000⟩ ⟨65023, 100000⟩ supTailN10To14AS08G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨9, 25⟩, [(⟨false, 74955543499379291⟩, ⟨false, 238942546187754046⟩), (⟨false, 77545557431810711⟩, ⟨false, 232021820806157034⟩), (⟨false, 79668352102016310⟩, ⟨false, 225570868167074438⟩), (⟨false, 81390456511525190⟩, ⟨false, 219545423350585481⟩), (⟨false, 82769652755473938⟩, ⟨false, 213908184875379442⟩)]⟩]
      [some ⟨⟨9, 25⟩, ⟨1701, 2048⟩, [⟨false, 84419570520156500⟩, ⟨false, 75748180436459289⟩, ⟨false, 68009898719853501⟩, ⟨false, 61101147121373695⟩, ⟨false, 54930182152461313⟩]⟩,
      some ⟨⟨1701, 2048⟩, ⟨1023, 1024⟩, [⟨false, 13016297740365250⟩, ⟨false, 12706676134384042⟩, ⟨false, 12406035678800375⟩, ⟨false, 12114090203533945⟩, ⟨false, 11830563124312016⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS08G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ ⟨129941333, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5267448434401316519⟩ ⟨15023, 50000⟩ ⟨65023, 100000⟩ supTailN10To14AS08G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS08G0B0_bds supTailN10To14ASl04_a0_eq supTailN10To14ASl04_endN_eq supTailN10To14ASl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G0B0.c ⟨⟨false, 4586731032460172702⟩, ⟨false, 4586731032460172702⟩⟩ ⟨⟨false, 27921866870899883565⟩, ⟨false, 27921866870899883565⟩⟩ ⟨⟨false, 346076932110687060⟩, ⟨false, 346076932110687060⟩⟩ ⟨⟨false, 631664101622670148⟩, ⟨false, 631664101622670148⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS08G0B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS08G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G0B0.c ⟨⟨false, 4586731032460172702⟩, ⟨false, 4586731032460172702⟩⟩ ⟨⟨false, 27921866870899883565⟩, ⟨false, 27921866870899883565⟩⟩ ⟨⟨false, 346076932110687060⟩, ⟨false, 346076932110687060⟩⟩ ⟨⟨false, 631664101622670148⟩, ⟨false, 631664101622670148⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS08G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G0B0.c ⟨⟨false, 4586731032460172702⟩, ⟨false, 4586731032460172702⟩⟩ ⟨⟨false, 27921866870899883565⟩, ⟨false, 27921866870899883565⟩⟩ ⟨⟨false, 346076932110687060⟩, ⟨false, 346076932110687060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS08G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS08G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G0B0.c ⟨⟨false, 4586731032460172702⟩, ⟨false, 4586731032460172702⟩⟩ ⟨⟨false, 27921866870899883565⟩, ⟨false, 27921866870899883565⟩⟩ ⟨⟨false, 346076932110687060⟩, ⟨false, 346076932110687060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS08G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS08G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G0B0.c ⟨⟨false, 4586731032460172702⟩, ⟨false, 4586731032460172702⟩⟩ ⟨⟨false, 27921866870899883565⟩, ⟨false, 27921866870899883565⟩⟩ ⟨⟨false, 346076932110687060⟩, ⟨false, 346076932110687060⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS08G0B0.highPanels))) = []))))))
    supTailN10To14AS08G0B0_fin

private theorem supTailN10To14AS08G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ ⟨129941333, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5267448434401316519⟩ supTailN10To14AS08G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS08G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS08G0B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS08G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS08G1_head :
    checkSupportHGroupHeader ⟨213, 64⟩ supTailN10To14AS08G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS08G1B0_bds :
    computeSubcellBounds ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ ⟨129941333, 250000000⟩ ⟨false, 5267448434401316519⟩
      ⟨65023, 100000⟩ ⟨165023, 200000⟩ supTailN10To14AS08G1B0 =
      some (⟨⟨false, 4738261037689977489⟩, ⟨false, 4738261037689977489⟩⟩, ⟨⟨false, 29486092967533701735⟩, ⟨false, 29486092967533701735⟩⟩, ⟨⟨false, 341188447171387061⟩, ⟨false, 341188447171387061⟩⟩, ⟨⟨false, 627186972016566440⟩, ⟨false, 627186972016566440⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS08G1B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G1B0.c
      ⟨⟨false, 4738261037689977489⟩, ⟨false, 4738261037689977489⟩⟩ ⟨⟨false, 29486092967533701735⟩, ⟨false, 29486092967533701735⟩⟩ ⟨⟨false, 341188447171387061⟩, ⟨false, 341188447171387061⟩⟩ ⟨⟨false, 627186972016566440⟩, ⟨false, 627186972016566440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS08G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 74307036742316511⟩, ⟨false, 245562510397334282⟩), (⟨false, 76960211769517131⟩, ⟨false, 238519592814893404⟩), (⟨false, 79150832431681658⟩, ⟨false, 231950347405702005⟩), (⟨false, 80942602635650535⟩, ⟨false, 225810052106630188⟩), (⟨false, 82392798946995782⟩, ⟨false, 220061718855456844⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS08G1B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G1B0.c
      ⟨⟨false, 4738261037689977489⟩, ⟨false, 4738261037689977489⟩⟩ ⟨⟨false, 29486092967533701735⟩, ⟨false, 29486092967533701735⟩⟩ ⟨⟨false, 341188447171387061⟩, ⟨false, 341188447171387061⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS08G1B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨2609, 3072⟩, [⟨false, 89394122866525168⟩, ⟨false, 80887885199076187⟩, ⟨false, 73238291053869739⟩, ⟨false, 66356149709343345⟩, ⟨false, 60161751724731066⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS08G1B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G1B0.c
      ⟨⟨false, 4738261037689977489⟩, ⟨false, 4738261037689977489⟩⟩ ⟨⟨false, 29486092967533701735⟩, ⟨false, 29486092967533701735⟩⟩ ⟨⟨false, 341188447171387061⟩, ⟨false, 341188447171387061⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS08G1B0.highPanels =
      [some ⟨⟨2609, 3072⟩, ⟨1023, 1024⟩, [⟨false, 10797371812553206⟩, ⟨false, 10589200804258051⟩, ⟨false, 10385859267339245⟩, ⟨false, 10187224603526093⟩, ⟨false, 9993177481536833⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS08G1B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ ⟨129941333, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨65023, 100000⟩ ⟨165023, 200000⟩ supTailN10To14AS08G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 74307036742316511⟩, ⟨false, 245562510397334282⟩), (⟨false, 76960211769517131⟩, ⟨false, 238519592814893404⟩), (⟨false, 79150832431681658⟩, ⟨false, 231950347405702005⟩), (⟨false, 80942602635650535⟩, ⟨false, 225810052106630188⟩), (⟨false, 82392798946995782⟩, ⟨false, 220061718855456844⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨2609, 3072⟩, [⟨false, 89394122866525168⟩, ⟨false, 80887885199076187⟩, ⟨false, 73238291053869739⟩, ⟨false, 66356149709343345⟩, ⟨false, 60161751724731066⟩]⟩,
      some ⟨⟨2609, 3072⟩, ⟨1023, 1024⟩, [⟨false, 10797371812553206⟩, ⟨false, 10589200804258051⟩, ⟨false, 10385859267339245⟩, ⟨false, 10187224603526093⟩, ⟨false, 9993177481536833⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS08G1B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ ⟨129941333, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5267448434401316519⟩ ⟨65023, 100000⟩ ⟨165023, 200000⟩ supTailN10To14AS08G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS08G1B0_bds supTailN10To14ASl04_a0_eq supTailN10To14ASl04_endN_eq supTailN10To14ASl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G1B0.c ⟨⟨false, 4738261037689977489⟩, ⟨false, 4738261037689977489⟩⟩ ⟨⟨false, 29486092967533701735⟩, ⟨false, 29486092967533701735⟩⟩ ⟨⟨false, 341188447171387061⟩, ⟨false, 341188447171387061⟩⟩ ⟨⟨false, 627186972016566440⟩, ⟨false, 627186972016566440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS08G1B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS08G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G1B0.c ⟨⟨false, 4738261037689977489⟩, ⟨false, 4738261037689977489⟩⟩ ⟨⟨false, 29486092967533701735⟩, ⟨false, 29486092967533701735⟩⟩ ⟨⟨false, 341188447171387061⟩, ⟨false, 341188447171387061⟩⟩ ⟨⟨false, 627186972016566440⟩, ⟨false, 627186972016566440⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS08G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G1B0.c ⟨⟨false, 4738261037689977489⟩, ⟨false, 4738261037689977489⟩⟩ ⟨⟨false, 29486092967533701735⟩, ⟨false, 29486092967533701735⟩⟩ ⟨⟨false, 341188447171387061⟩, ⟨false, 341188447171387061⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS08G1B0.highPanels)) (congrArg₂ List.append supTailN10To14AS08G1B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G1B0.c ⟨⟨false, 4738261037689977489⟩, ⟨false, 4738261037689977489⟩⟩ ⟨⟨false, 29486092967533701735⟩, ⟨false, 29486092967533701735⟩⟩ ⟨⟨false, 341188447171387061⟩, ⟨false, 341188447171387061⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS08G1B0.highPanels)) (congrArg₂ List.append supTailN10To14AS08G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G1B0.c ⟨⟨false, 4738261037689977489⟩, ⟨false, 4738261037689977489⟩⟩ ⟨⟨false, 29486092967533701735⟩, ⟨false, 29486092967533701735⟩⟩ ⟨⟨false, 341188447171387061⟩, ⟨false, 341188447171387061⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS08G1B0.highPanels))) = []))))))
    supTailN10To14AS08G1B0_fin

private theorem supTailN10To14AS08G1_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ ⟨129941333, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5267448434401316519⟩ supTailN10To14AS08G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS08G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS08G1B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS08G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS08G2_head :
    checkSupportHGroupHeader ⟨213, 64⟩ supTailN10To14AS08G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS08G2B0_bds :
    computeSubcellBounds ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ ⟨129941333, 250000000⟩ ⟨false, 5267448434401316519⟩
      ⟨165023, 200000⟩ ⟨1, 1⟩ supTailN10To14AS08G2B0 =
      some (⟨⟨false, 4840512899366124489⟩, ⟨false, 4840512899366124489⟩⟩, ⟨⟨false, 29825338124958905127⟩, ⟨false, 29825338124958905127⟩⟩, ⟨⟨false, 332925339922495300⟩, ⟨false, 332925339922495300⟩⟩, ⟨⟨false, 619545626911520748⟩, ⟨false, 619545626911520748⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS08G2B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G2B0.c
      ⟨⟨false, 4840512899366124489⟩, ⟨false, 4840512899366124489⟩⟩ ⟨⟨false, 29825338124958905127⟩, ⟨false, 29825338124958905127⟩⟩ ⟨⟨false, 332925339922495300⟩, ⟨false, 332925339922495300⟩⟩ ⟨⟨false, 619545626911520748⟩, ⟨false, 619545626911520748⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS08G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 71306244047952637⟩, ⟨false, 249761811914599134⟩), (⟨false, 73555282364342043⟩, ⟨false, 242534197333888904⟩), (⟨false, 75335420221042429⟩, ⟨false, 235797084293642047⟩), (⟨false, 76711999817049690⟩, ⟨false, 229504916790250455⟩), (⟨false, 77743696311683358⟩, ⟨false, 223618793342214050⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS08G2B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G2B0.c
      ⟨⟨false, 4840512899366124489⟩, ⟨false, 4840512899366124489⟩⟩ ⟨⟨false, 29825338124958905127⟩, ⟨false, 29825338124958905127⟩⟩ ⟨⟨false, 332925339922495300⟩, ⟨false, 332925339922495300⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS08G2B0.highPanels =
      [some ⟨⟨19, 50⟩, ⟨7819, 9216⟩, [⟨false, 89635578376351677⟩, ⟨false, 81443310792103775⟩, ⟨false, 74044706273857477⟩, ⟨false, 67360162386745354⟩, ⟨false, 61318309060701654⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS08G2B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G2B0.c
      ⟨⟨false, 4840512899366124489⟩, ⟨false, 4840512899366124489⟩⟩ ⟨⟨false, 29825338124958905127⟩, ⟨false, 29825338124958905127⟩⟩ ⟨⟨false, 332925339922495300⟩, ⟨false, 332925339922495300⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS08G2B0.highPanels =
      [some ⟨⟨7819, 9216⟩, ⟨1023, 1024⟩, [⟨false, 11102991040761305⟩, ⟨false, 10906230790198101⟩, ⟨false, 10713704846484626⟩, ⟨false, 10525313345646027⟩, ⟨false, 10340958896209486⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS08G2B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ ⟨129941333, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨165023, 200000⟩ ⟨1, 1⟩ supTailN10To14AS08G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 71306244047952637⟩, ⟨false, 249761811914599134⟩), (⟨false, 73555282364342043⟩, ⟨false, 242534197333888904⟩), (⟨false, 75335420221042429⟩, ⟨false, 235797084293642047⟩), (⟨false, 76711999817049690⟩, ⟨false, 229504916790250455⟩), (⟨false, 77743696311683358⟩, ⟨false, 223618793342214050⟩)]⟩]
      [some ⟨⟨19, 50⟩, ⟨7819, 9216⟩, [⟨false, 89635578376351677⟩, ⟨false, 81443310792103775⟩, ⟨false, 74044706273857477⟩, ⟨false, 67360162386745354⟩, ⟨false, 61318309060701654⟩]⟩,
      some ⟨⟨7819, 9216⟩, ⟨1023, 1024⟩, [⟨false, 11102991040761305⟩, ⟨false, 10906230790198101⟩, ⟨false, 10713704846484626⟩, ⟨false, 10525313345646027⟩, ⟨false, 10340958896209486⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS08G2B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ ⟨129941333, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5267448434401316519⟩ ⟨165023, 200000⟩ ⟨1, 1⟩ supTailN10To14AS08G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS08G2B0_bds supTailN10To14ASl04_a0_eq supTailN10To14ASl04_endN_eq supTailN10To14ASl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G2B0.c ⟨⟨false, 4840512899366124489⟩, ⟨false, 4840512899366124489⟩⟩ ⟨⟨false, 29825338124958905127⟩, ⟨false, 29825338124958905127⟩⟩ ⟨⟨false, 332925339922495300⟩, ⟨false, 332925339922495300⟩⟩ ⟨⟨false, 619545626911520748⟩, ⟨false, 619545626911520748⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS08G2B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS08G2B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G2B0.c ⟨⟨false, 4840512899366124489⟩, ⟨false, 4840512899366124489⟩⟩ ⟨⟨false, 29825338124958905127⟩, ⟨false, 29825338124958905127⟩⟩ ⟨⟨false, 332925339922495300⟩, ⟨false, 332925339922495300⟩⟩ ⟨⟨false, 619545626911520748⟩, ⟨false, 619545626911520748⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS08G2B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G2B0.c ⟨⟨false, 4840512899366124489⟩, ⟨false, 4840512899366124489⟩⟩ ⟨⟨false, 29825338124958905127⟩, ⟨false, 29825338124958905127⟩⟩ ⟨⟨false, 332925339922495300⟩, ⟨false, 332925339922495300⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS08G2B0.highPanels)) (congrArg₂ List.append supTailN10To14AS08G2B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G2B0.c ⟨⟨false, 4840512899366124489⟩, ⟨false, 4840512899366124489⟩⟩ ⟨⟨false, 29825338124958905127⟩, ⟨false, 29825338124958905127⟩⟩ ⟨⟨false, 332925339922495300⟩, ⟨false, 332925339922495300⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS08G2B0.highPanels)) (congrArg₂ List.append supTailN10To14AS08G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ supTailN10To14AS08G2B0.c ⟨⟨false, 4840512899366124489⟩, ⟨false, 4840512899366124489⟩⟩ ⟨⟨false, 29825338124958905127⟩, ⟨false, 29825338124958905127⟩⟩ ⟨⟨false, 332925339922495300⟩, ⟨false, 332925339922495300⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS08G2B0.highPanels))) = []))))))
    supTailN10To14AS08G2B0_fin

private theorem supTailN10To14AS08G2_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨243, 80⟩ ⟨213, 64⟩ ⟨293, 32⟩ ⟨129941333, 250000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5267448434401316519⟩ supTailN10To14AS08G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS08G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS08G2B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS08G2B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN10To14AStrip08_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip08 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN10To14AStrip08_head supTailN10To14AStrip08_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN10To14AS08G0, supTailN10To14AS08G1, supTailN10To14AS08G2] at hgrp
  cases hgrp with
  | head => exact supTailN10To14AS08G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN10To14AS08G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN10To14AS08G2_ok
      | tail _ hgrp =>
        nomatch hgrp

private theorem supTailN10To14AStrip09_dbase :
    computeStripDBaseHi supTailN10To14AStrip09.rhoLo supTailN10To14AStrip09.rhoHi supTailN10To14AStrip09.R
      supTailN10To14AStrip09.bRhoHiHi supTailN10To14AStrip09.bRhoLoHi supTailN10To14AStrip09.sRhoLo = some ⟨false, 5624907404033713760⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AStrip09_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip09 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS09G0_head :
    checkSupportHGroupHeader ⟨579, 160⟩ supTailN10To14AS09G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS09G0B0_bds :
    computeSubcellBounds ⟨213, 64⟩ ⟨579, 160⟩ ⟨779, 80⟩ ⟨48710881, 100000000⟩ ⟨false, 5624907404033713760⟩
      ⟨27633, 100000⟩ ⟨1, 1⟩ supTailN10To14AS09G0B0 =
      some (⟨⟨false, 5325056199402874471⟩, ⟨false, 5325056199402874471⟩⟩, ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩, ⟨⟨false, 411787582919779744⟩, ⟨false, 411787582919779744⟩⟩, ⟨⟨false, 689027401253599801⟩, ⟨false, 689027401253599801⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS09G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨213, 64⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN10To14AS09G0B0.c
      ⟨⟨false, 5325056199402874471⟩, ⟨false, 5325056199402874471⟩⟩ ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩ ⟨⟨false, 411787582919779744⟩, ⟨false, 411787582919779744⟩⟩ ⟨⟨false, 689027401253599801⟩, ⟨false, 689027401253599801⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS09G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨41, 100⟩, [(⟨false, 76781377476792262⟩, ⟨false, 271847625504605779⟩), (⟨false, 79636016945797556⟩, ⟨false, 264348823198257570⟩), (⟨false, 81996799122936926⟩, ⟨false, 257332577598564414⟩), (⟨false, 83926060256089823⟩, ⟨false, 250756959807277252⟩), (⟨false, 85479276126184234⟩, ⟨false, 244585320389731733⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS09G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨213, 64⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN10To14AS09G0B0.c
      ⟨⟨false, 5325056199402874471⟩, ⟨false, 5325056199402874471⟩⟩ ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩ ⟨⟨false, 411787582919779744⟩, ⟨false, 411787582919779744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS09G0B0.highPanels =
      [some ⟨⟨41, 100⟩, ⟨2617, 3072⟩, [⟨false, 94261630442955005⟩, ⟨false, 87013308935945020⟩, ⟨false, 80351236029512233⟩, ⟨false, 74226802247365881⟩, ⟨false, 68595321430321680⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS09G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨213, 64⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN10To14AS09G0B0.c
      ⟨⟨false, 5325056199402874471⟩, ⟨false, 5325056199402874471⟩⟩ ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩ ⟨⟨false, 411787582919779744⟩, ⟨false, 411787582919779744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS09G0B0.highPanels =
      [some ⟨⟨2617, 3072⟩, ⟨1023, 1024⟩, [⟨false, 10714317867744476⟩, ⟨false, 10534910324863198⟩, ⟨false, 10359028535724838⟩, ⟨false, 10186597211774635⟩, ⟨false, 10017542748604794⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS09G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨213, 64⟩ ⟨579, 160⟩ ⟨779, 80⟩ ⟨48710881, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨27633, 100000⟩ ⟨1, 1⟩ supTailN10To14AS09G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨41, 100⟩, [(⟨false, 76781377476792262⟩, ⟨false, 271847625504605779⟩), (⟨false, 79636016945797556⟩, ⟨false, 264348823198257570⟩), (⟨false, 81996799122936926⟩, ⟨false, 257332577598564414⟩), (⟨false, 83926060256089823⟩, ⟨false, 250756959807277252⟩), (⟨false, 85479276126184234⟩, ⟨false, 244585320389731733⟩)]⟩]
      [some ⟨⟨41, 100⟩, ⟨2617, 3072⟩, [⟨false, 94261630442955005⟩, ⟨false, 87013308935945020⟩, ⟨false, 80351236029512233⟩, ⟨false, 74226802247365881⟩, ⟨false, 68595321430321680⟩]⟩,
      some ⟨⟨2617, 3072⟩, ⟨1023, 1024⟩, [⟨false, 10714317867744476⟩, ⟨false, 10534910324863198⟩, ⟨false, 10359028535724838⟩, ⟨false, 10186597211774635⟩, ⟨false, 10017542748604794⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS09G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨213, 64⟩ ⟨579, 160⟩ ⟨779, 80⟩ ⟨48710881, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5624907404033713760⟩ ⟨27633, 100000⟩ ⟨1, 1⟩ supTailN10To14AS09G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS09G0B0_bds supTailN10To14ASl04_a0_eq supTailN10To14ASl04_endN_eq supTailN10To14ASl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨213, 64⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN10To14AS09G0B0.c ⟨⟨false, 5325056199402874471⟩, ⟨false, 5325056199402874471⟩⟩ ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩ ⟨⟨false, 411787582919779744⟩, ⟨false, 411787582919779744⟩⟩ ⟨⟨false, 689027401253599801⟩, ⟨false, 689027401253599801⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS09G0B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS09G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨213, 64⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN10To14AS09G0B0.c ⟨⟨false, 5325056199402874471⟩, ⟨false, 5325056199402874471⟩⟩ ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩ ⟨⟨false, 411787582919779744⟩, ⟨false, 411787582919779744⟩⟩ ⟨⟨false, 689027401253599801⟩, ⟨false, 689027401253599801⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS09G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨213, 64⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN10To14AS09G0B0.c ⟨⟨false, 5325056199402874471⟩, ⟨false, 5325056199402874471⟩⟩ ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩ ⟨⟨false, 411787582919779744⟩, ⟨false, 411787582919779744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS09G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS09G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨213, 64⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN10To14AS09G0B0.c ⟨⟨false, 5325056199402874471⟩, ⟨false, 5325056199402874471⟩⟩ ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩ ⟨⟨false, 411787582919779744⟩, ⟨false, 411787582919779744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS09G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS09G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨213, 64⟩ ⟨579, 160⟩ ⟨779, 80⟩ supTailN10To14AS09G0B0.c ⟨⟨false, 5325056199402874471⟩, ⟨false, 5325056199402874471⟩⟩ ⟨⟨false, 35155058989191442956⟩, ⟨false, 35155058989191442956⟩⟩ ⟨⟨false, 411787582919779744⟩, ⟨false, 411787582919779744⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS09G0B0.highPanels))) = []))))))
    supTailN10To14AS09G0B0_fin

private theorem supTailN10To14AS09G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨213, 64⟩ ⟨579, 160⟩ ⟨779, 80⟩ ⟨48710881, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 5624907404033713760⟩ supTailN10To14AS09G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS09G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS09G0B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS09G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN10To14AStrip09_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip09 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN10To14AStrip09_head supTailN10To14AStrip09_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN10To14AS09G0] at hgrp
  cases hgrp with
  | head => exact supTailN10To14AS09G0_ok
  | tail _ hgrp =>
    nomatch hgrp

private theorem supTailN10To14AStrip10_dbase :
    computeStripDBaseHi supTailN10To14AStrip10.rhoLo supTailN10To14AStrip10.rhoHi supTailN10To14AStrip10.R
      supTailN10To14AStrip10.bRhoHiHi supTailN10To14AStrip10.bRhoLoHi supTailN10To14AStrip10.sRhoLo = some ⟨false, 6455741905165613249⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AStrip10_head :
    checkSupportStripHeader [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip10 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS10G0_head :
    checkSupportHGroupHeader ⟨21, 5⟩ supTailN10To14AS10G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS10G0B0_bds :
    computeSubcellBounds ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ ⟨21589889, 50000000⟩ ⟨false, 6455741905165613249⟩
      ⟨23809, 100000⟩ ⟨123809, 200000⟩ supTailN10To14AS10G0B0 =
      some (⟨⟨false, 5555980612168102887⟩, ⟨false, 5555980612168102887⟩⟩, ⟨⟨false, 44477705083761648078⟩, ⟨false, 44477705083761648078⟩⟩, ⟨⟨false, 558960386318732543⟩, ⟨false, 558960386318732543⟩⟩, ⟨⟨false, 802768615237427906⟩, ⟨false, 802768615237427906⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS10G0B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G0B0.c
      ⟨⟨false, 5555980612168102887⟩, ⟨false, 5555980612168102887⟩⟩ ⟨⟨false, 44477705083761648078⟩, ⟨false, 44477705083761648078⟩⟩ ⟨⟨false, 558960386318732543⟩, ⟨false, 558960386318732543⟩⟩ ⟨⟨false, 802768615237427906⟩, ⟨false, 802768615237427906⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS10G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨2, 5⟩, [(⟨false, 79594238917273686⟩, ⟨false, 278689476440232843⟩), (⟨false, 83321564444380648⟩, ⟨false, 271738182472959579⟩), (⟨false, 86575013299814208⟩, ⟨false, 265179361253656169⟩), (⟨false, 89404108998988897⟩, ⟨false, 258985008169288878⟩), (⟨false, 91853170231687855⟩, ⟨false, 253130904650552380⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS10G0B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G0B0.c
      ⟨⟨false, 5555980612168102887⟩, ⟨false, 5555980612168102887⟩⟩ ⟨⟨false, 44477705083761648078⟩, ⟨false, 44477705083761648078⟩⟩ ⟨⟨false, 558960386318732543⟩, ⟨false, 558960386318732543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS10G0B0.highPanels =
      [some ⟨⟨2, 5⟩, ⟨631, 768⟩, [⟨false, 100806246114111663⟩, ⟨false, 93462501785048486⟩, ⟨false, 86670083323593821⟩, ⟨false, 80386902570433854⟩, ⟨false, 74574126777501114⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS10G0B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G0B0.c
      ⟨⟨false, 5555980612168102887⟩, ⟨false, 5555980612168102887⟩⟩ ⟨⟨false, 44477705083761648078⟩, ⟨false, 44477705083761648078⟩⟩ ⟨⟨false, 558960386318732543⟩, ⟨false, 558960386318732543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS10G0B0.highPanels =
      [some ⟨⟨631, 768⟩, ⟨1023, 1024⟩, [⟨false, 14631470096519856⟩, ⟨false, 14298576004064489⟩, ⟨false, 13974448046886912⟩, ⟨false, 13658835759913236⟩, ⟨false, 13351496190285525⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS10G0B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ ⟨21589889, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨23809, 100000⟩ ⟨123809, 200000⟩ supTailN10To14AS10G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨2, 5⟩, [(⟨false, 79594238917273686⟩, ⟨false, 278689476440232843⟩), (⟨false, 83321564444380648⟩, ⟨false, 271738182472959579⟩), (⟨false, 86575013299814208⟩, ⟨false, 265179361253656169⟩), (⟨false, 89404108998988897⟩, ⟨false, 258985008169288878⟩), (⟨false, 91853170231687855⟩, ⟨false, 253130904650552380⟩)]⟩]
      [some ⟨⟨2, 5⟩, ⟨631, 768⟩, [⟨false, 100806246114111663⟩, ⟨false, 93462501785048486⟩, ⟨false, 86670083323593821⟩, ⟨false, 80386902570433854⟩, ⟨false, 74574126777501114⟩]⟩,
      some ⟨⟨631, 768⟩, ⟨1023, 1024⟩, [⟨false, 14631470096519856⟩, ⟨false, 14298576004064489⟩, ⟨false, 13974448046886912⟩, ⟨false, 13658835759913236⟩, ⟨false, 13351496190285525⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS10G0B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ ⟨21589889, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6455741905165613249⟩ ⟨23809, 100000⟩ ⟨123809, 200000⟩ supTailN10To14AS10G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS10G0B0_bds supTailN10To14ASl04_a0_eq supTailN10To14ASl04_endN_eq supTailN10To14ASl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G0B0.c ⟨⟨false, 5555980612168102887⟩, ⟨false, 5555980612168102887⟩⟩ ⟨⟨false, 44477705083761648078⟩, ⟨false, 44477705083761648078⟩⟩ ⟨⟨false, 558960386318732543⟩, ⟨false, 558960386318732543⟩⟩ ⟨⟨false, 802768615237427906⟩, ⟨false, 802768615237427906⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS10G0B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS10G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G0B0.c ⟨⟨false, 5555980612168102887⟩, ⟨false, 5555980612168102887⟩⟩ ⟨⟨false, 44477705083761648078⟩, ⟨false, 44477705083761648078⟩⟩ ⟨⟨false, 558960386318732543⟩, ⟨false, 558960386318732543⟩⟩ ⟨⟨false, 802768615237427906⟩, ⟨false, 802768615237427906⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS10G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G0B0.c ⟨⟨false, 5555980612168102887⟩, ⟨false, 5555980612168102887⟩⟩ ⟨⟨false, 44477705083761648078⟩, ⟨false, 44477705083761648078⟩⟩ ⟨⟨false, 558960386318732543⟩, ⟨false, 558960386318732543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS10G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS10G0B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G0B0.c ⟨⟨false, 5555980612168102887⟩, ⟨false, 5555980612168102887⟩⟩ ⟨⟨false, 44477705083761648078⟩, ⟨false, 44477705083761648078⟩⟩ ⟨⟨false, 558960386318732543⟩, ⟨false, 558960386318732543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS10G0B0.highPanels)) (congrArg₂ List.append supTailN10To14AS10G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G0B0.c ⟨⟨false, 5555980612168102887⟩, ⟨false, 5555980612168102887⟩⟩ ⟨⟨false, 44477705083761648078⟩, ⟨false, 44477705083761648078⟩⟩ ⟨⟨false, 558960386318732543⟩, ⟨false, 558960386318732543⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS10G0B0.highPanels))) = []))))))
    supTailN10To14AS10G0B0_fin

private theorem supTailN10To14AS10G0_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ ⟨21589889, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6455741905165613249⟩ supTailN10To14AS10G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS10G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS10G0B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS10G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS10G1_head :
    checkSupportHGroupHeader ⟨21, 5⟩ supTailN10To14AS10G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS10G1B0_bds :
    computeSubcellBounds ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ ⟨21589889, 50000000⟩ ⟨false, 6455741905165613249⟩
      ⟨123809, 200000⟩ ⟨323809, 400000⟩ supTailN10To14AS10G1B0 =
      some (⟨⟨false, 5709649071167847649⟩, ⟨false, 5709649071167847649⟩⟩, ⟨⟨false, 46481859832707209794⟩, ⟨false, 46481859832707209794⟩⟩, ⟨⟨false, 552658793140178580⟩, ⟨false, 552658793140178580⟩⟩, ⟨⟨false, 798230673002095861⟩, ⟨false, 798230673002095861⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS10G1B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G1B0.c
      ⟨⟨false, 5709649071167847649⟩, ⟨false, 5709649071167847649⟩⟩ ⟨⟨false, 46481859832707209794⟩, ⟨false, 46481859832707209794⟩⟩ ⟨⟨false, 552658793140178580⟩, ⟨false, 552658793140178580⟩⟩ ⟨⟨false, 798230673002095861⟩, ⟨false, 798230673002095861⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS10G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨41, 100⟩, [(⟨false, 77503506669143435⟩, ⟨false, 283920954926291477⟩), (⟨false, 80987250917955562⟩, ⟨false, 276818453399651484⟩), (⟨false, 83989401773669400⟩, ⟨false, 270118748167590334⟩), (⟨false, 86562767889356428⟩, ⟨false, 263794221031461962⟩), (⟨false, 88755255828767205⟩, ⟨false, 257817396851751964⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS10G1B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G1B0.c
      ⟨⟨false, 5709649071167847649⟩, ⟨false, 5709649071167847649⟩⟩ ⟨⟨false, 46481859832707209794⟩, ⟨false, 46481859832707209794⟩⟩ ⟨⟨false, 552658793140178580⟩, ⟨false, 552658793140178580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS10G1B0.highPanels =
      [some ⟨⟨41, 100⟩, ⟨7883, 9216⟩, [⟨false, 105558703634950680⟩, ⟨false, 98466604789085070⟩, ⟨false, 91873526023054976⟩, ⟨false, 85743454388878743⟩, ⟨false, 80043018437970815⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS10G1B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G1B0.c
      ⟨⟨false, 5709649071167847649⟩, ⟨false, 5709649071167847649⟩⟩ ⟨⟨false, 46481859832707209794⟩, ⟨false, 46481859832707209794⟩⟩ ⟨⟨false, 552658793140178580⟩, ⟨false, 552658793140178580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS10G1B0.highPanels =
      [some ⟨⟨7883, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10312451660858671⟩, ⟨false, 10148751562985432⟩, ⟨false, 9988034902357409⟩, ⟨false, 9830242988158664⟩, ⟨false, 9675318336686255⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS10G1B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ ⟨21589889, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨123809, 200000⟩ ⟨323809, 400000⟩ supTailN10To14AS10G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨41, 100⟩, [(⟨false, 77503506669143435⟩, ⟨false, 283920954926291477⟩), (⟨false, 80987250917955562⟩, ⟨false, 276818453399651484⟩), (⟨false, 83989401773669400⟩, ⟨false, 270118748167590334⟩), (⟨false, 86562767889356428⟩, ⟨false, 263794221031461962⟩), (⟨false, 88755255828767205⟩, ⟨false, 257817396851751964⟩)]⟩]
      [some ⟨⟨41, 100⟩, ⟨7883, 9216⟩, [⟨false, 105558703634950680⟩, ⟨false, 98466604789085070⟩, ⟨false, 91873526023054976⟩, ⟨false, 85743454388878743⟩, ⟨false, 80043018437970815⟩]⟩,
      some ⟨⟨7883, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10312451660858671⟩, ⟨false, 10148751562985432⟩, ⟨false, 9988034902357409⟩, ⟨false, 9830242988158664⟩, ⟨false, 9675318336686255⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS10G1B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ ⟨21589889, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6455741905165613249⟩ ⟨123809, 200000⟩ ⟨323809, 400000⟩ supTailN10To14AS10G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS10G1B0_bds supTailN10To14ASl04_a0_eq supTailN10To14ASl04_endN_eq supTailN10To14ASl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G1B0.c ⟨⟨false, 5709649071167847649⟩, ⟨false, 5709649071167847649⟩⟩ ⟨⟨false, 46481859832707209794⟩, ⟨false, 46481859832707209794⟩⟩ ⟨⟨false, 552658793140178580⟩, ⟨false, 552658793140178580⟩⟩ ⟨⟨false, 798230673002095861⟩, ⟨false, 798230673002095861⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS10G1B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS10G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G1B0.c ⟨⟨false, 5709649071167847649⟩, ⟨false, 5709649071167847649⟩⟩ ⟨⟨false, 46481859832707209794⟩, ⟨false, 46481859832707209794⟩⟩ ⟨⟨false, 552658793140178580⟩, ⟨false, 552658793140178580⟩⟩ ⟨⟨false, 798230673002095861⟩, ⟨false, 798230673002095861⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS10G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G1B0.c ⟨⟨false, 5709649071167847649⟩, ⟨false, 5709649071167847649⟩⟩ ⟨⟨false, 46481859832707209794⟩, ⟨false, 46481859832707209794⟩⟩ ⟨⟨false, 552658793140178580⟩, ⟨false, 552658793140178580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS10G1B0.highPanels)) (congrArg₂ List.append supTailN10To14AS10G1B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G1B0.c ⟨⟨false, 5709649071167847649⟩, ⟨false, 5709649071167847649⟩⟩ ⟨⟨false, 46481859832707209794⟩, ⟨false, 46481859832707209794⟩⟩ ⟨⟨false, 552658793140178580⟩, ⟨false, 552658793140178580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS10G1B0.highPanels)) (congrArg₂ List.append supTailN10To14AS10G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G1B0.c ⟨⟨false, 5709649071167847649⟩, ⟨false, 5709649071167847649⟩⟩ ⟨⟨false, 46481859832707209794⟩, ⟨false, 46481859832707209794⟩⟩ ⟨⟨false, 552658793140178580⟩, ⟨false, 552658793140178580⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS10G1B0.highPanels))) = []))))))
    supTailN10To14AS10G1B0_fin

private theorem supTailN10To14AS10G1_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ ⟨21589889, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6455741905165613249⟩ supTailN10To14AS10G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS10G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS10G1B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS10G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN10To14AS10G2_head :
    checkSupportHGroupHeader ⟨21, 5⟩ supTailN10To14AS10G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS10G2B0_bds :
    computeSubcellBounds ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ ⟨21589889, 50000000⟩ ⟨false, 6455741905165613249⟩
      ⟨323809, 400000⟩ ⟨1, 1⟩ supTailN10To14AS10G2B0 =
      some (⟨⟨false, 5827564840573008341⟩, ⟨false, 5827564840573008341⟩⟩, ⟨⟨false, 46981753579659647242⟩, ⟨false, 46981753579659647242⟩⟩, ⟨⟨false, 543944308934689117⟩, ⟨false, 543944308934689117⟩⟩, ⟨⟨false, 791912300118714771⟩, ⟨false, 791912300118714771⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS10G2B0_low0 :
    evalSupportLowChunk16 [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G2B0.c
      ⟨⟨false, 5827564840573008341⟩, ⟨false, 5827564840573008341⟩⟩ ⟨⟨false, 46981753579659647242⟩, ⟨false, 46981753579659647242⟩⟩ ⟨⟨false, 543944308934689117⟩, ⟨false, 543944308934689117⟩⟩ ⟨⟨false, 791912300118714771⟩, ⟨false, 791912300118714771⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS10G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨21, 50⟩, [(⟨false, 76877785181378483⟩, ⟨false, 289246051929468905⟩), (⟨false, 80293442734105679⟩, ⟨false, 282001404740010132⟩), (⟨false, 83226615100429540⟩, ⟨false, 275169166305206337⟩), (⟨false, 85728727463129318⟩, ⟨false, 268721790272291940⟩), (⟨false, 87847930186211087⟩, ⟨false, 262629035772312864⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS10G2B0_high0 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G2B0.c
      ⟨⟨false, 5827564840573008341⟩, ⟨false, 5827564840573008341⟩⟩ ⟨⟨false, 46981753579659647242⟩, ⟨false, 46981753579659647242⟩⟩ ⟨⟨false, 543944308934689117⟩, ⟨false, 543944308934689117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN10To14AS10G2B0.highPanels =
      [some ⟨⟨21, 50⟩, ⟨7883, 9216⟩, [⟨false, 104147914994141223⟩, ⟨false, 97415509134925854⟩, ⟨false, 91138856528941858⟩, ⟨false, 85286310879323982⟩, ⟨false, 79828459253222694⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS10G2B0_high1 :
    evalSupportHighChunk16 [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G2B0.c
      ⟨⟨false, 5827564840573008341⟩, ⟨false, 5827564840573008341⟩⟩ ⟨⟨false, 46981753579659647242⟩, ⟨false, 46981753579659647242⟩⟩ ⟨⟨false, 543944308934689117⟩, ⟨false, 543944308934689117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN10To14AS10G2B0.highPanels =
      [some ⟨⟨7883, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10369579217235031⟩, ⟨false, 10210447277320346⟩, ⟨false, 10054115022701500⟩, ⟨false, 9900529315667906⟩, ⟨false, 9749638072705346⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN10To14AS10G2B0_fin :
    checkSupportSubcellHeaderAndFinish [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ ⟨21589889, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨323809, 400000⟩ ⟨1, 1⟩ supTailN10To14AS10G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨21, 50⟩, [(⟨false, 76877785181378483⟩, ⟨false, 289246051929468905⟩), (⟨false, 80293442734105679⟩, ⟨false, 282001404740010132⟩), (⟨false, 83226615100429540⟩, ⟨false, 275169166305206337⟩), (⟨false, 85728727463129318⟩, ⟨false, 268721790272291940⟩), (⟨false, 87847930186211087⟩, ⟨false, 262629035772312864⟩)]⟩]
      [some ⟨⟨21, 50⟩, ⟨7883, 9216⟩, [⟨false, 104147914994141223⟩, ⟨false, 97415509134925854⟩, ⟨false, 91138856528941858⟩, ⟨false, 85286310879323982⟩, ⟨false, 79828459253222694⟩]⟩,
      some ⟨⟨7883, 9216⟩, ⟨1023, 1024⟩, [⟨false, 10369579217235031⟩, ⟨false, 10210447277320346⟩, ⟨false, 10054115022701500⟩, ⟨false, 9900529315667906⟩, ⟨false, 9749638072705346⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN10To14AS10G2B0_ok :
    checkSupportSubcellSpec [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ ⟨21589889, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6455741905165613249⟩ ⟨323809, 400000⟩ ⟨1, 1⟩ supTailN10To14AS10G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN10To14AS10G2B0_bds supTailN10To14ASl04_a0_eq supTailN10To14ASl04_endN_eq supTailN10To14ASl04_endH_eq
    (Eq.trans (evalSupportLowChunks_step [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G2B0.c ⟨⟨false, 5827564840573008341⟩, ⟨false, 5827564840573008341⟩⟩ ⟨⟨false, 46981753579659647242⟩, ⟨false, 46981753579659647242⟩⟩ ⟨⟨false, 543944308934689117⟩, ⟨false, 543944308934689117⟩⟩ ⟨⟨false, 791912300118714771⟩, ⟨false, 791912300118714771⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS10G2B0.lowPanels)) (congrArg₂ List.append supTailN10To14AS10G2B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G2B0.c ⟨⟨false, 5827564840573008341⟩, ⟨false, 5827564840573008341⟩⟩ ⟨⟨false, 46981753579659647242⟩, ⟨false, 46981753579659647242⟩⟩ ⟨⟨false, 543944308934689117⟩, ⟨false, 543944308934689117⟩⟩ ⟨⟨false, 791912300118714771⟩, ⟨false, 791912300118714771⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN10To14AS10G2B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G2B0.c ⟨⟨false, 5827564840573008341⟩, ⟨false, 5827564840573008341⟩⟩ ⟨⟨false, 46981753579659647242⟩, ⟨false, 46981753579659647242⟩⟩ ⟨⟨false, 543944308934689117⟩, ⟨false, 543944308934689117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN10To14AS10G2B0.highPanels)) (congrArg₂ List.append supTailN10To14AS10G2B0_high0 (Eq.trans (evalSupportHighChunks_step [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G2B0.c ⟨⟨false, 5827564840573008341⟩, ⟨false, 5827564840573008341⟩⟩ ⟨⟨false, 46981753579659647242⟩, ⟨false, 46981753579659647242⟩⟩ ⟨⟨false, 543944308934689117⟩, ⟨false, 543944308934689117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN10To14AS10G2B0.highPanels)) (congrArg₂ List.append supTailN10To14AS10G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ supTailN10To14AS10G2B0.c ⟨⟨false, 5827564840573008341⟩, ⟨false, 5827564840573008341⟩⟩ ⟨⟨false, 46981753579659647242⟩, ⟨false, 46981753579659647242⟩⟩ ⟨⟨false, 543944308934689117⟩, ⟨false, 543944308934689117⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN10To14AS10G2B0.highPanels))) = []))))))
    supTailN10To14AS10G2B0_fin

private theorem supTailN10To14AS10G2_ok :
    checkSupportHGroupSpec [10, 11, 12, 13, 14] ⟨579, 160⟩ ⟨21, 5⟩ ⟨109, 10⟩ ⟨21589889, 50000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 6455741905165613249⟩ supTailN10To14AS10G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN10To14AS10G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN10To14AS10G2B0] at hsc
  cases hsc with
  | head => exact supTailN10To14AS10G2B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN10To14AStrip10_ok :
    checkSupportStripSpec [10, 11, 12, 13, 14] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN10To14AStrip10 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN10To14AStrip10_head supTailN10To14AStrip10_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN10To14AS10G0, supTailN10To14AS10G1, supTailN10To14AS10G2] at hgrp
  cases hgrp with
  | head => exact supTailN10To14AS10G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN10To14AS10G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN10To14AS10G2_ok
      | tail _ hgrp =>
        nomatch hgrp

end BerryEsseen
