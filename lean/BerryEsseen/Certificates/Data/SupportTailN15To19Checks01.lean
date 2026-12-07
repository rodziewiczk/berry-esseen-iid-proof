module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN15To19Data

/-!
# Bounded-Support Prawitz Upper-Tail Cover `15 ≤ n ≤ 19` on `[19/10, 29/5]` (`R = 2r + 5/2`) — Kernel Verification (Slice 01)
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN15To19Sl01_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Sl01_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Sl01_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Strip04_dbase :
    computeStripDBaseHi supTailN15To19Strip04.rhoLo supTailN15To19Strip04.rhoHi supTailN15To19Strip04.R
      supTailN15To19Strip04.bRhoHiHi supTailN15To19Strip04.bRhoLoHi supTailN15To19Strip04.sRhoLo = some ⟨false, 4403415268357774656⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Strip04_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip04 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S04G0_head :
    checkSupportHGroupHeader ⟨421, 160⟩ supTailN15To19S04G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S04G0B0_bds :
    computeSubcellBounds ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩ ⟨false, 4403415268357774656⟩
      ⟨9501, 25000⟩ ⟨34501, 50000⟩ supTailN15To19S04G0B0 =
      some (⟨⟨false, 3829163605605582657⟩, ⟨false, 3829163605605582657⟩⟩, ⟨⟨false, 17234635643584018889⟩, ⟨false, 17234635643584018889⟩⟩, ⟨⟨false, 209579292658055813⟩, ⟨false, 209579292658055813⟩⟩, ⟨⟨false, 491557192426033398⟩, ⟨false, 491557192426033398⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G0B0.c
      ⟨⟨false, 3829163605605582657⟩, ⟨false, 3829163605605582657⟩⟩ ⟨⟨false, 17234635643584018889⟩, ⟨false, 17234635643584018889⟩⟩ ⟨⟨false, 209579292658055813⟩, ⟨false, 209579292658055813⟩⟩ ⟨⟨false, 491557192426033398⟩, ⟨false, 491557192426033398⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S04G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨31, 100⟩, [(⟨false, 65040887527350708⟩, ⟨false, 174704965484739318⟩), (⟨false, 65294920280079332⟩, ⟨false, 170306014276947888⟩), (⟨false, 65408283788880564⟩, ⟨false, 166190831627692948⟩), (⟨false, 65421204574585120⟩, ⟨false, 162333988779881282⟩), (⟨false, 65354512527138380⟩, ⟨false, 158712805189766678⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G0B0.c
      ⟨⟨false, 3829163605605582657⟩, ⟨false, 3829163605605582657⟩⟩ ⟨⟨false, 17234635643584018889⟩, ⟨false, 17234635643584018889⟩⟩ ⟨⟨false, 209579292658055813⟩, ⟨false, 209579292658055813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S04G0B0.highPanels =
      [some ⟨⟨31, 100⟩, ⟨6369, 8192⟩, [⟨false, 27632733038775523⟩, ⟨false, 23834787761176947⟩, ⟨false, 20591187871057669⟩, ⟨false, 17817424001010718⟩, ⟨false, 15442301298231356⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G0B0.c
      ⟨⟨false, 3829163605605582657⟩, ⟨false, 3829163605605582657⟩⟩ ⟨⟨false, 17234635643584018889⟩, ⟨false, 17234635643584018889⟩⟩ ⟨⟨false, 209579292658055813⟩, ⟨false, 209579292658055813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S04G0B0.highPanels =
      [some ⟨⟨6369, 8192⟩, ⟨1023, 1024⟩, [⟨false, 15740935988841095⟩, ⟨false, 15189044623628776⟩, ⟨false, 14665196379900816⟩, ⟨false, 14167728210898929⟩, ⟨false, 13696208854415195⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨9501, 25000⟩ ⟨34501, 50000⟩ supTailN15To19S04G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨31, 100⟩, [(⟨false, 65040887527350708⟩, ⟨false, 174704965484739318⟩), (⟨false, 65294920280079332⟩, ⟨false, 170306014276947888⟩), (⟨false, 65408283788880564⟩, ⟨false, 166190831627692948⟩), (⟨false, 65421204574585120⟩, ⟨false, 162333988779881282⟩), (⟨false, 65354512527138380⟩, ⟨false, 158712805189766678⟩)]⟩]
      [some ⟨⟨31, 100⟩, ⟨6369, 8192⟩, [⟨false, 27632733038775523⟩, ⟨false, 23834787761176947⟩, ⟨false, 20591187871057669⟩, ⟨false, 17817424001010718⟩, ⟨false, 15442301298231356⟩]⟩,
      some ⟨⟨6369, 8192⟩, ⟨1023, 1024⟩, [⟨false, 15740935988841095⟩, ⟨false, 15189044623628776⟩, ⟨false, 14665196379900816⟩, ⟨false, 14167728210898929⟩, ⟨false, 13696208854415195⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S04G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4403415268357774656⟩ ⟨9501, 25000⟩ ⟨34501, 50000⟩ supTailN15To19S04G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S04G0B0_bds supTailN15To19Sl01_a0_eq supTailN15To19Sl01_endN_eq supTailN15To19Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G0B0.c ⟨⟨false, 3829163605605582657⟩, ⟨false, 3829163605605582657⟩⟩ ⟨⟨false, 17234635643584018889⟩, ⟨false, 17234635643584018889⟩⟩ ⟨⟨false, 209579292658055813⟩, ⟨false, 209579292658055813⟩⟩ ⟨⟨false, 491557192426033398⟩, ⟨false, 491557192426033398⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S04G0B0.lowPanels)) (congrArg₂ List.append supTailN15To19S04G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G0B0.c ⟨⟨false, 3829163605605582657⟩, ⟨false, 3829163605605582657⟩⟩ ⟨⟨false, 17234635643584018889⟩, ⟨false, 17234635643584018889⟩⟩ ⟨⟨false, 209579292658055813⟩, ⟨false, 209579292658055813⟩⟩ ⟨⟨false, 491557192426033398⟩, ⟨false, 491557192426033398⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN15To19S04G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G0B0.c ⟨⟨false, 3829163605605582657⟩, ⟨false, 3829163605605582657⟩⟩ ⟨⟨false, 17234635643584018889⟩, ⟨false, 17234635643584018889⟩⟩ ⟨⟨false, 209579292658055813⟩, ⟨false, 209579292658055813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S04G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S04G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G0B0.c ⟨⟨false, 3829163605605582657⟩, ⟨false, 3829163605605582657⟩⟩ ⟨⟨false, 17234635643584018889⟩, ⟨false, 17234635643584018889⟩⟩ ⟨⟨false, 209579292658055813⟩, ⟨false, 209579292658055813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S04G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S04G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G0B0.c ⟨⟨false, 3829163605605582657⟩, ⟨false, 3829163605605582657⟩⟩ ⟨⟨false, 17234635643584018889⟩, ⟨false, 17234635643584018889⟩⟩ ⟨⟨false, 209579292658055813⟩, ⟨false, 209579292658055813⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S04G0B0.highPanels))) = []))))))
    supTailN15To19S04G0B0_fin

private theorem supTailN15To19S04G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4403415268357774656⟩ supTailN15To19S04G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S04G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S04G0B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S04G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN15To19S04G1_head :
    checkSupportHGroupHeader ⟨421, 160⟩ supTailN15To19S04G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S04G1B0_bds :
    computeSubcellBounds ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩ ⟨false, 4403415268357774656⟩
      ⟨34501, 50000⟩ ⟨84501, 100000⟩ supTailN15To19S04G1B0 =
      some (⟨⟨false, 3989504654419042810⟩, ⟨false, 3989504654419042810⟩⟩, ⟨⟨false, 18421908090394084009⟩, ⟨false, 18421908090394084009⟩⟩, ⟨⟨false, 206480201836381257⟩, ⟨false, 206480201836381257⟩⟩, ⟨⟨false, 487909279449290785⟩, ⟨false, 487909279449290785⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G1B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G1B0.c
      ⟨⟨false, 3989504654419042810⟩, ⟨false, 3989504654419042810⟩⟩ ⟨⟨false, 18421908090394084009⟩, ⟨false, 18421908090394084009⟩⟩ ⟨⟨false, 206480201836381257⟩, ⟨false, 206480201836381257⟩⟩ ⟨⟨false, 487909279449290785⟩, ⟨false, 487909279449290785⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S04G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨543, 2560⟩, [(⟨false, 26615641505441730⟩, ⟨false, 163667522024384002⟩), (⟨false, 27391662996141273⟩, ⟨false, 160974386969042330⟩), (⟨false, 28089279460304849⟩, ⟨false, 158376792205780604⟩), (⟨false, 28714376102963660⟩, ⟨false, 155870343230329955⟩), (⟨false, 29272345951474236⟩, ⟨false, 153450760717221868⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G1B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G1B0.c
      ⟨⟨false, 3989504654419042810⟩, ⟨false, 3989504654419042810⟩⟩ ⟨⟨false, 18421908090394084009⟩, ⟨false, 18421908090394084009⟩⟩ ⟨⟨false, 206480201836381257⟩, ⟨false, 206480201836381257⟩⟩ ⟨⟨false, 487909279449290785⟩, ⟨false, 487909279449290785⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S04G1B0.lowPanels =
      [some ⟨⟨543, 2560⟩, ⟨33, 100⟩, [(⟨false, 31081641925725437⟩, ⟨false, 19729004069654553⟩), (⟨false, 29994717831552381⟩, ⟨false, 17773281379637642⟩), (⟨false, 28850418303457352⟩, ⟨false, 16022519184224804⟩), (⟨false, 27671327169628377⟩, ⟨false, 14454031634155648⟩), (⟨false, 26476021131941833⟩, ⟨false, 13047774257443927⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G1B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G1B0.c
      ⟨⟨false, 3989504654419042810⟩, ⟨false, 3989504654419042810⟩⟩ ⟨⟨false, 18421908090394084009⟩, ⟨false, 18421908090394084009⟩⟩ ⟨⟨false, 206480201836381257⟩, ⟨false, 206480201836381257⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S04G1B0.highPanels =
      [some ⟨⟨33, 100⟩, ⟨6419, 8192⟩, [⟨false, 29735346570442207⟩, ⟨false, 25829439201242601⟩, ⟨false, 22464009389413377⟩, ⟨false, 19561558041678636⟩, ⟨false, 17055995490187453⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G1B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G1B0.c
      ⟨⟨false, 3989504654419042810⟩, ⟨false, 3989504654419042810⟩⟩ ⟨⟨false, 18421908090394084009⟩, ⟨false, 18421908090394084009⟩⟩ ⟨⟨false, 206480201836381257⟩, ⟨false, 206480201836381257⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S04G1B0.highPanels =
      [some ⟨⟨6419, 8192⟩, ⟨1023, 1024⟩, [⟨false, 14835194652698508⟩, ⟨false, 14302032469195213⟩, ⟨false, 13795112388887813⟩, ⟨false, 13312943987278782⟩, ⟨false, 12854127907014336⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G1B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨34501, 50000⟩ ⟨84501, 100000⟩ supTailN15To19S04G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨543, 2560⟩, [(⟨false, 26615641505441730⟩, ⟨false, 163667522024384002⟩), (⟨false, 27391662996141273⟩, ⟨false, 160974386969042330⟩), (⟨false, 28089279460304849⟩, ⟨false, 158376792205780604⟩), (⟨false, 28714376102963660⟩, ⟨false, 155870343230329955⟩), (⟨false, 29272345951474236⟩, ⟨false, 153450760717221868⟩)]⟩,
      some ⟨⟨543, 2560⟩, ⟨33, 100⟩, [(⟨false, 31081641925725437⟩, ⟨false, 19729004069654553⟩), (⟨false, 29994717831552381⟩, ⟨false, 17773281379637642⟩), (⟨false, 28850418303457352⟩, ⟨false, 16022519184224804⟩), (⟨false, 27671327169628377⟩, ⟨false, 14454031634155648⟩), (⟨false, 26476021131941833⟩, ⟨false, 13047774257443927⟩)]⟩]
      [some ⟨⟨33, 100⟩, ⟨6419, 8192⟩, [⟨false, 29735346570442207⟩, ⟨false, 25829439201242601⟩, ⟨false, 22464009389413377⟩, ⟨false, 19561558041678636⟩, ⟨false, 17055995490187453⟩]⟩,
      some ⟨⟨6419, 8192⟩, ⟨1023, 1024⟩, [⟨false, 14835194652698508⟩, ⟨false, 14302032469195213⟩, ⟨false, 13795112388887813⟩, ⟨false, 13312943987278782⟩, ⟨false, 12854127907014336⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S04G1B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4403415268357774656⟩ ⟨34501, 50000⟩ ⟨84501, 100000⟩ supTailN15To19S04G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S04G1B0_bds supTailN15To19Sl01_a0_eq supTailN15To19Sl01_endN_eq supTailN15To19Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G1B0.c ⟨⟨false, 3989504654419042810⟩, ⟨false, 3989504654419042810⟩⟩ ⟨⟨false, 18421908090394084009⟩, ⟨false, 18421908090394084009⟩⟩ ⟨⟨false, 206480201836381257⟩, ⟨false, 206480201836381257⟩⟩ ⟨⟨false, 487909279449290785⟩, ⟨false, 487909279449290785⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S04G1B0.lowPanels)) (congrArg₂ List.append supTailN15To19S04G1B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G1B0.c ⟨⟨false, 3989504654419042810⟩, ⟨false, 3989504654419042810⟩⟩ ⟨⟨false, 18421908090394084009⟩, ⟨false, 18421908090394084009⟩⟩ ⟨⟨false, 206480201836381257⟩, ⟨false, 206480201836381257⟩⟩ ⟨⟨false, 487909279449290785⟩, ⟨false, 487909279449290785⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S04G1B0.lowPanels)) (congrArg₂ List.append supTailN15To19S04G1B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G1B0.c ⟨⟨false, 3989504654419042810⟩, ⟨false, 3989504654419042810⟩⟩ ⟨⟨false, 18421908090394084009⟩, ⟨false, 18421908090394084009⟩⟩ ⟨⟨false, 206480201836381257⟩, ⟨false, 206480201836381257⟩⟩ ⟨⟨false, 487909279449290785⟩, ⟨false, 487909279449290785⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S04G1B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G1B0.c ⟨⟨false, 3989504654419042810⟩, ⟨false, 3989504654419042810⟩⟩ ⟨⟨false, 18421908090394084009⟩, ⟨false, 18421908090394084009⟩⟩ ⟨⟨false, 206480201836381257⟩, ⟨false, 206480201836381257⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S04G1B0.highPanels)) (congrArg₂ List.append supTailN15To19S04G1B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G1B0.c ⟨⟨false, 3989504654419042810⟩, ⟨false, 3989504654419042810⟩⟩ ⟨⟨false, 18421908090394084009⟩, ⟨false, 18421908090394084009⟩⟩ ⟨⟨false, 206480201836381257⟩, ⟨false, 206480201836381257⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S04G1B0.highPanels)) (congrArg₂ List.append supTailN15To19S04G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G1B0.c ⟨⟨false, 3989504654419042810⟩, ⟨false, 3989504654419042810⟩⟩ ⟨⟨false, 18421908090394084009⟩, ⟨false, 18421908090394084009⟩⟩ ⟨⟨false, 206480201836381257⟩, ⟨false, 206480201836381257⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S04G1B0.highPanels))) = []))))))
    supTailN15To19S04G1B0_fin

private theorem supTailN15To19S04G1_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4403415268357774656⟩ supTailN15To19S04G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S04G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S04G1B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S04G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN15To19S04G2_head :
    checkSupportHGroupHeader ⟨421, 160⟩ supTailN15To19S04G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S04G2B0_bds :
    computeSubcellBounds ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩ ⟨false, 4403415268357774656⟩
      ⟨84501, 100000⟩ ⟨184501, 200000⟩ supTailN15To19S04G2B0 =
      some (⟨⟨false, 3988554396508694424⟩, ⟨false, 3988554396508694424⟩⟩, ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩, ⟨⟨false, 198860854270336581⟩, ⟨false, 198860854270336581⟩⟩, ⟨⟨false, 478822467426873550⟩, ⟨false, 478822467426873550⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G2B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G2B0.c
      ⟨⟨false, 3988554396508694424⟩, ⟨false, 3988554396508694424⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 198860854270336581⟩, ⟨false, 198860854270336581⟩⟩ ⟨⟨false, 478822467426873550⟩, ⟨false, 478822467426873550⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S04G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5933, 25600⟩, [(⟨false, 32602951648219669⟩, ⟨false, 168006706372685186⟩), (⟨false, 33336216050764781⟩, ⟨false, 164862060522530577⟩), (⟨false, 33969000778710102⟩, ⟨false, 161848691152396011⟩), (⟨false, 34510545629816777⟩, ⟨false, 158959053896120601⟩), (⟨false, 34969301944269043⟩, ⟨false, 156186553472050678⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G2B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G2B0.c
      ⟨⟨false, 3988554396508694424⟩, ⟨false, 3988554396508694424⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 198860854270336581⟩, ⟨false, 198860854270336581⟩⟩ ⟨⟨false, 478822467426873550⟩, ⟨false, 478822467426873550⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S04G2B0.lowPanels =
      [some ⟨⟨5933, 25600⟩, ⟨33, 100⟩, [(⟨false, 25547931340147429⟩, ⟨false, 13386411964885129⟩), (⟨false, 24461816482126793⟩, ⟨false, 11890346174745506⟩), (⟨false, 23347647440626487⟩, ⟨false, 10567613801693488⟩), (⟨false, 22225324759884653⟩, ⟨false, 9397404387992739⟩), (⟨false, 21113553069495526⟩, ⟨false, 8361492277768478⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G2B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G2B0.c
      ⟨⟨false, 3988554396508694424⟩, ⟨false, 3988554396508694424⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 198860854270336581⟩, ⟨false, 198860854270336581⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S04G2B0.highPanels =
      [some ⟨⟨33, 100⟩, ⟨1683, 2048⟩, [⟨false, 33617232051127872⟩, ⟨false, 29509302810208653⟩, ⟨false, 25952288621356670⟩, ⟨false, 22868105269791427⟩, ⟨false, 20190128646172629⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G2B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G2B0.c
      ⟨⟨false, 3988554396508694424⟩, ⟨false, 3988554396508694424⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 198860854270336581⟩, ⟨false, 198860854270336581⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S04G2B0.highPanels =
      [some ⟨⟨1683, 2048⟩, ⟨1023, 1024⟩, [⟨false, 12529985510433208⟩, ⟨false, 12233516664883111⟩, ⟨false, 11946888456157659⟩, ⟨false, 11669723618828355⟩, ⟨false, 11401660348702915⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G2B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨84501, 100000⟩ ⟨184501, 200000⟩ supTailN15To19S04G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5933, 25600⟩, [(⟨false, 32602951648219669⟩, ⟨false, 168006706372685186⟩), (⟨false, 33336216050764781⟩, ⟨false, 164862060522530577⟩), (⟨false, 33969000778710102⟩, ⟨false, 161848691152396011⟩), (⟨false, 34510545629816777⟩, ⟨false, 158959053896120601⟩), (⟨false, 34969301944269043⟩, ⟨false, 156186553472050678⟩)]⟩,
      some ⟨⟨5933, 25600⟩, ⟨33, 100⟩, [(⟨false, 25547931340147429⟩, ⟨false, 13386411964885129⟩), (⟨false, 24461816482126793⟩, ⟨false, 11890346174745506⟩), (⟨false, 23347647440626487⟩, ⟨false, 10567613801693488⟩), (⟨false, 22225324759884653⟩, ⟨false, 9397404387992739⟩), (⟨false, 21113553069495526⟩, ⟨false, 8361492277768478⟩)]⟩]
      [some ⟨⟨33, 100⟩, ⟨1683, 2048⟩, [⟨false, 33617232051127872⟩, ⟨false, 29509302810208653⟩, ⟨false, 25952288621356670⟩, ⟨false, 22868105269791427⟩, ⟨false, 20190128646172629⟩]⟩,
      some ⟨⟨1683, 2048⟩, ⟨1023, 1024⟩, [⟨false, 12529985510433208⟩, ⟨false, 12233516664883111⟩, ⟨false, 11946888456157659⟩, ⟨false, 11669723618828355⟩, ⟨false, 11401660348702915⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S04G2B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4403415268357774656⟩ ⟨84501, 100000⟩ ⟨184501, 200000⟩ supTailN15To19S04G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S04G2B0_bds supTailN15To19Sl01_a0_eq supTailN15To19Sl01_endN_eq supTailN15To19Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G2B0.c ⟨⟨false, 3988554396508694424⟩, ⟨false, 3988554396508694424⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 198860854270336581⟩, ⟨false, 198860854270336581⟩⟩ ⟨⟨false, 478822467426873550⟩, ⟨false, 478822467426873550⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S04G2B0.lowPanels)) (congrArg₂ List.append supTailN15To19S04G2B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G2B0.c ⟨⟨false, 3988554396508694424⟩, ⟨false, 3988554396508694424⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 198860854270336581⟩, ⟨false, 198860854270336581⟩⟩ ⟨⟨false, 478822467426873550⟩, ⟨false, 478822467426873550⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S04G2B0.lowPanels)) (congrArg₂ List.append supTailN15To19S04G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G2B0.c ⟨⟨false, 3988554396508694424⟩, ⟨false, 3988554396508694424⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 198860854270336581⟩, ⟨false, 198860854270336581⟩⟩ ⟨⟨false, 478822467426873550⟩, ⟨false, 478822467426873550⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S04G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G2B0.c ⟨⟨false, 3988554396508694424⟩, ⟨false, 3988554396508694424⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 198860854270336581⟩, ⟨false, 198860854270336581⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S04G2B0.highPanels)) (congrArg₂ List.append supTailN15To19S04G2B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G2B0.c ⟨⟨false, 3988554396508694424⟩, ⟨false, 3988554396508694424⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 198860854270336581⟩, ⟨false, 198860854270336581⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S04G2B0.highPanels)) (congrArg₂ List.append supTailN15To19S04G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G2B0.c ⟨⟨false, 3988554396508694424⟩, ⟨false, 3988554396508694424⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 198860854270336581⟩, ⟨false, 198860854270336581⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S04G2B0.highPanels))) = []))))))
    supTailN15To19S04G2B0_fin

private theorem supTailN15To19S04G2_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4403415268357774656⟩ supTailN15To19S04G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S04G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S04G2B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S04G2B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN15To19S04G3_head :
    checkSupportHGroupHeader ⟨421, 160⟩ supTailN15To19S04G3 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S04G3B0_bds :
    computeSubcellBounds ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩ ⟨false, 4403415268357774656⟩
      ⟨184501, 200000⟩ ⟨384501, 400000⟩ supTailN15To19S04G3B0 =
      some (⟨⟨false, 3985403386857210340⟩, ⟨false, 3985403386857210340⟩⟩, ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩, ⟨⟨false, 194474193712172423⟩, ⟨false, 194474193712172423⟩⟩, ⟨⟨false, 473511858375100517⟩, ⟨false, 473511858375100517⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G3B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G3B0.c
      ⟨⟨false, 3985403386857210340⟩, ⟨false, 3985403386857210340⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 194474193712172423⟩, ⟨false, 194474193712172423⟩⟩ ⟨⟨false, 473511858375100517⟩, ⟨false, 473511858375100517⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S04G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1609, 6400⟩, [(⟨false, 38216619020768355⟩, ⟨false, 172330560944921686⟩), (⟨false, 38865372774641652⟩, ⟨false, 168799096493202697⟩), (⟨false, 39396376586059917⟩, ⟨false, 165433842279803199⟩), (⟨false, 39822490446483360⟩, ⟨false, 162224096274750329⟩), (⟨false, 40155309038683177⟩, ⟨false, 159160391468037319⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G3B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G3B0.c
      ⟨⟨false, 3985403386857210340⟩, ⟨false, 3985403386857210340⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 194474193712172423⟩, ⟨false, 194474193712172423⟩⟩ ⟨⟨false, 473511858375100517⟩, ⟨false, 473511858375100517⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S04G3B0.lowPanels =
      [some ⟨⟨1609, 6400⟩, ⟨33, 100⟩, [(⟨false, 20179556841406144⟩, ⟨false, 9098719730569255⟩), (⟨false, 19217337960588769⟩, ⟨false, 7990802526722176⟩), (⟨false, 18240534086318306⟩, ⟨false, 7021045692283138⟩), (⟨false, 17264605069807813⟩, ⟨false, 6171814710027751⟩), (⟨false, 16301810442617338⟩, ⟨false, 5427775637287096⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G3B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G3B0.c
      ⟨⟨false, 3985403386857210340⟩, ⟨false, 3985403386857210340⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 194474193712172423⟩, ⟨false, 194474193712172423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S04G3B0.highPanels =
      [some ⟨⟨33, 100⟩, ⟨1683, 2048⟩, [⟨false, 33455812323732441⟩, ⟨false, 29357354928868589⟩, ⟨false, 25809507489657750⟩, ⟨false, 22734110120517931⟩, ⟨false, 20064491153293319⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G3B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G3B0.c
      ⟨⟨false, 3985403386857210340⟩, ⟨false, 3985403386857210340⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 194474193712172423⟩, ⟨false, 194474193712172423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S04G3B0.highPanels =
      [some ⟨⟨1683, 2048⟩, ⟨1023, 1024⟩, [⟨false, 12476442633612695⟩, ⟨false, 12178050303929655⟩, ⟨false, 11889641380483790⟩, ⟨false, 11610830143853338⟩, ⟨false, 11341246809613646⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G3B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨184501, 200000⟩ ⟨384501, 400000⟩ supTailN15To19S04G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1609, 6400⟩, [(⟨false, 38216619020768355⟩, ⟨false, 172330560944921686⟩), (⟨false, 38865372774641652⟩, ⟨false, 168799096493202697⟩), (⟨false, 39396376586059917⟩, ⟨false, 165433842279803199⟩), (⟨false, 39822490446483360⟩, ⟨false, 162224096274750329⟩), (⟨false, 40155309038683177⟩, ⟨false, 159160391468037319⟩)]⟩,
      some ⟨⟨1609, 6400⟩, ⟨33, 100⟩, [(⟨false, 20179556841406144⟩, ⟨false, 9098719730569255⟩), (⟨false, 19217337960588769⟩, ⟨false, 7990802526722176⟩), (⟨false, 18240534086318306⟩, ⟨false, 7021045692283138⟩), (⟨false, 17264605069807813⟩, ⟨false, 6171814710027751⟩), (⟨false, 16301810442617338⟩, ⟨false, 5427775637287096⟩)]⟩]
      [some ⟨⟨33, 100⟩, ⟨1683, 2048⟩, [⟨false, 33455812323732441⟩, ⟨false, 29357354928868589⟩, ⟨false, 25809507489657750⟩, ⟨false, 22734110120517931⟩, ⟨false, 20064491153293319⟩]⟩,
      some ⟨⟨1683, 2048⟩, ⟨1023, 1024⟩, [⟨false, 12476442633612695⟩, ⟨false, 12178050303929655⟩, ⟨false, 11889641380483790⟩, ⟨false, 11610830143853338⟩, ⟨false, 11341246809613646⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S04G3B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4403415268357774656⟩ ⟨184501, 200000⟩ ⟨384501, 400000⟩ supTailN15To19S04G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S04G3B0_bds supTailN15To19Sl01_a0_eq supTailN15To19Sl01_endN_eq supTailN15To19Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G3B0.c ⟨⟨false, 3985403386857210340⟩, ⟨false, 3985403386857210340⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 194474193712172423⟩, ⟨false, 194474193712172423⟩⟩ ⟨⟨false, 473511858375100517⟩, ⟨false, 473511858375100517⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S04G3B0.lowPanels)) (congrArg₂ List.append supTailN15To19S04G3B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G3B0.c ⟨⟨false, 3985403386857210340⟩, ⟨false, 3985403386857210340⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 194474193712172423⟩, ⟨false, 194474193712172423⟩⟩ ⟨⟨false, 473511858375100517⟩, ⟨false, 473511858375100517⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S04G3B0.lowPanels)) (congrArg₂ List.append supTailN15To19S04G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G3B0.c ⟨⟨false, 3985403386857210340⟩, ⟨false, 3985403386857210340⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 194474193712172423⟩, ⟨false, 194474193712172423⟩⟩ ⟨⟨false, 473511858375100517⟩, ⟨false, 473511858375100517⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S04G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G3B0.c ⟨⟨false, 3985403386857210340⟩, ⟨false, 3985403386857210340⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 194474193712172423⟩, ⟨false, 194474193712172423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S04G3B0.highPanels)) (congrArg₂ List.append supTailN15To19S04G3B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G3B0.c ⟨⟨false, 3985403386857210340⟩, ⟨false, 3985403386857210340⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 194474193712172423⟩, ⟨false, 194474193712172423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S04G3B0.highPanels)) (congrArg₂ List.append supTailN15To19S04G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G3B0.c ⟨⟨false, 3985403386857210340⟩, ⟨false, 3985403386857210340⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 194474193712172423⟩, ⟨false, 194474193712172423⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S04G3B0.highPanels))) = []))))))
    supTailN15To19S04G3B0_fin

private theorem supTailN15To19S04G3_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4403415268357774656⟩ supTailN15To19S04G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S04G3_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S04G3B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S04G3B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN15To19S04G4_head :
    checkSupportHGroupHeader ⟨421, 160⟩ supTailN15To19S04G4 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S04G4B0_bds :
    computeSubcellBounds ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩ ⟨false, 4403415268357774656⟩
      ⟨384501, 400000⟩ ⟨1, 1⟩ supTailN15To19S04G4B0 =
      some (⟨⟨false, 4005495324857267727⟩, ⟨false, 4005495324857267727⟩⟩, ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩, ⟨⟨false, 192136616739304889⟩, ⟨false, 192136616739304889⟩⟩, ⟨⟨false, 470657452146620636⟩, ⟨false, 470657452146620636⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G4B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G4B0.c
      ⟨⟨false, 4005495324857267727⟩, ⟨false, 4005495324857267727⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 192136616739304889⟩, ⟨false, 192136616739304889⟩⟩ ⟨⟨false, 470657452146620636⟩, ⟨false, 470657452146620636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S04G4B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5933, 25600⟩, [(⟨false, 31213699649796693⟩, ⟨false, 169347900720938366⟩), (⟨false, 31944872267286413⟩, ⟨false, 166233438693678419⟩), (⟨false, 32580162411899379⟩, ⟨false, 163245999470407377⟩), (⟨false, 33128196323702020⟩, ⟨false, 160378830444985210⟩), (⟨false, 33596784978266447⟩, ⟨false, 157625471133145762⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G4B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G4B0.c
      ⟨⟨false, 4005495324857267727⟩, ⟨false, 4005495324857267727⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 192136616739304889⟩, ⟨false, 192136616739304889⟩⟩ ⟨⟨false, 470657452146620636⟩, ⟨false, 470657452146620636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S04G4B0.lowPanels =
      [some ⟨⟨5933, 25600⟩, ⟨33, 100⟩, [(⟨false, 25156707224973049⟩, ⟨false, 14061637099818263⟩), (⟨false, 24148721104189947⟩, ⟨false, 12527954362867117⟩), (⟨false, 23105384499599923⟩, ⟨false, 11167714746917290⟩), (⟨false, 22046573714365975⟩, ⟨false, 9960590466513625⟩), (⟨false, 20988119143708662⟩, ⟨false, 8888718510749318⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G4B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G4B0.c
      ⟨⟨false, 4005495324857267727⟩, ⟨false, 4005495324857267727⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 192136616739304889⟩, ⟨false, 192136616739304889⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S04G4B0.highPanels =
      [some ⟨⟨33, 100⟩, ⟨1689, 2048⟩, [⟨false, 34024962263320801⟩, ⟨false, 29849546789963245⟩, ⟨false, 26230545938777172⟩, ⟨false, 23089865224984399⟩, ⟨false, 20360750812044158⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G4B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G4B0.c
      ⟨⟨false, 4005495324857267727⟩, ⟨false, 4005495324857267727⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 192136616739304889⟩, ⟨false, 192136616739304889⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S04G4B0.highPanels =
      [some ⟨⟨1689, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11734291585164231⟩, ⟨false, 11432762574315369⟩, ⟨false, 11141704432547063⟩, ⟨false, 10860699448282577⟩, ⟨false, 10589347751126945⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S04G4B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨384501, 400000⟩ ⟨1, 1⟩ supTailN15To19S04G4B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5933, 25600⟩, [(⟨false, 31213699649796693⟩, ⟨false, 169347900720938366⟩), (⟨false, 31944872267286413⟩, ⟨false, 166233438693678419⟩), (⟨false, 32580162411899379⟩, ⟨false, 163245999470407377⟩), (⟨false, 33128196323702020⟩, ⟨false, 160378830444985210⟩), (⟨false, 33596784978266447⟩, ⟨false, 157625471133145762⟩)]⟩,
      some ⟨⟨5933, 25600⟩, ⟨33, 100⟩, [(⟨false, 25156707224973049⟩, ⟨false, 14061637099818263⟩), (⟨false, 24148721104189947⟩, ⟨false, 12527954362867117⟩), (⟨false, 23105384499599923⟩, ⟨false, 11167714746917290⟩), (⟨false, 22046573714365975⟩, ⟨false, 9960590466513625⟩), (⟨false, 20988119143708662⟩, ⟨false, 8888718510749318⟩)]⟩]
      [some ⟨⟨33, 100⟩, ⟨1689, 2048⟩, [⟨false, 34024962263320801⟩, ⟨false, 29849546789963245⟩, ⟨false, 26230545938777172⟩, ⟨false, 23089865224984399⟩, ⟨false, 20360750812044158⟩]⟩,
      some ⟨⟨1689, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11734291585164231⟩, ⟨false, 11432762574315369⟩, ⟨false, 11141704432547063⟩, ⟨false, 10860699448282577⟩, ⟨false, 10589347751126945⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S04G4B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4403415268357774656⟩ ⟨384501, 400000⟩ ⟨1, 1⟩ supTailN15To19S04G4B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S04G4B0_bds supTailN15To19Sl01_a0_eq supTailN15To19Sl01_endN_eq supTailN15To19Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G4B0.c ⟨⟨false, 4005495324857267727⟩, ⟨false, 4005495324857267727⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 192136616739304889⟩, ⟨false, 192136616739304889⟩⟩ ⟨⟨false, 470657452146620636⟩, ⟨false, 470657452146620636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S04G4B0.lowPanels)) (congrArg₂ List.append supTailN15To19S04G4B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G4B0.c ⟨⟨false, 4005495324857267727⟩, ⟨false, 4005495324857267727⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 192136616739304889⟩, ⟨false, 192136616739304889⟩⟩ ⟨⟨false, 470657452146620636⟩, ⟨false, 470657452146620636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S04G4B0.lowPanels)) (congrArg₂ List.append supTailN15To19S04G4B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G4B0.c ⟨⟨false, 4005495324857267727⟩, ⟨false, 4005495324857267727⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 192136616739304889⟩, ⟨false, 192136616739304889⟩⟩ ⟨⟨false, 470657452146620636⟩, ⟨false, 470657452146620636⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S04G4B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G4B0.c ⟨⟨false, 4005495324857267727⟩, ⟨false, 4005495324857267727⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 192136616739304889⟩, ⟨false, 192136616739304889⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S04G4B0.highPanels)) (congrArg₂ List.append supTailN15To19S04G4B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G4B0.c ⟨⟨false, 4005495324857267727⟩, ⟨false, 4005495324857267727⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 192136616739304889⟩, ⟨false, 192136616739304889⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S04G4B0.highPanels)) (congrArg₂ List.append supTailN15To19S04G4B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ supTailN15To19S04G4B0.c ⟨⟨false, 4005495324857267727⟩, ⟨false, 4005495324857267727⟩⟩ ⟨⟨false, 18629839722088137679⟩, ⟨false, 18629839722088137679⟩⟩ ⟨⟨false, 192136616739304889⟩, ⟨false, 192136616739304889⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S04G4B0.highPanels))) = []))))))
    supTailN15To19S04G4B0_fin

private theorem supTailN15To19S04G4_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨191, 80⟩ ⟨421, 160⟩ ⟨621, 80⟩ ⟨61592079, 100000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4403415268357774656⟩ supTailN15To19S04G4 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S04G4_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S04G4B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S04G4B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN15To19Strip04_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip04 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN15To19Strip04_head supTailN15To19Strip04_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN15To19S04G0, supTailN15To19S04G1, supTailN15To19S04G2, supTailN15To19S04G3, supTailN15To19S04G4] at hgrp
  cases hgrp with
  | head => exact supTailN15To19S04G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN15To19S04G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN15To19S04G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supTailN15To19S04G3_ok
        | tail _ hgrp =>
          cases hgrp with
          | head => exact supTailN15To19S04G4_ok
          | tail _ hgrp =>
            nomatch hgrp

private theorem supTailN15To19Strip05_dbase :
    computeStripDBaseHi supTailN15To19Strip05.rhoLo supTailN15To19Strip05.rhoHi supTailN15To19Strip05.R
      supTailN15To19Strip05.bRhoHiHi supTailN15To19Strip05.bRhoLoHi supTailN15To19Strip05.sRhoLo = some ⟨false, 4697119482053788241⟩ := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19Strip05_head :
    checkSupportStripHeader [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip05 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S05G0_head :
    checkSupportHGroupHeader ⟨23, 8⟩ supTailN15To19S05G0 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S05G0B0_bds :
    computeSubcellBounds ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ ⟨23161329, 40000000⟩ ⟨false, 4697119482053788241⟩
      ⟨17391, 50000⟩ ⟨67391, 100000⟩ supTailN15To19S05G0B0 =
      some (⟨⟨false, 4091614656914285302⟩, ⟨false, 4091614656914285302⟩⟩, ⟨⟨false, 20721944970071675073⟩, ⟨false, 20721944970071675073⟩⟩, ⟨⟨false, 253974052610591104⟩, ⟨false, 253974052610591104⟩⟩, ⟨⟨false, 541121194250328000⟩, ⟨false, 541121194250328000⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S05G0B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G0B0.c
      ⟨⟨false, 4091614656914285302⟩, ⟨false, 4091614656914285302⟩⟩ ⟨⟨false, 20721944970071675073⟩, ⟨false, 20721944970071675073⟩⟩ ⟨⟨false, 253974052610591104⟩, ⟨false, 253974052610591104⟩⟩ ⟨⟨false, 541121194250328000⟩, ⟨false, 541121194250328000⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S05G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨33, 100⟩, [(⟨false, 71851510942461440⟩, ⟨false, 187857991297791979⟩), (⟨false, 72287808427064168⟩, ⟨false, 183226124566516680⟩), (⟨false, 72556711689195565⟩, ⟨false, 178885541080549822⟩), (⟨false, 72688053796486333⟩, ⟨false, 174810944820273565⟩), (⟨false, 72727353702268244⟩, ⟨false, 170979596243568164⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S05G0B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G0B0.c
      ⟨⟨false, 4091614656914285302⟩, ⟨false, 4091614656914285302⟩⟩ ⟨⟨false, 20721944970071675073⟩, ⟨false, 20721944970071675073⟩⟩ ⟨⟨false, 253974052610591104⟩, ⟨false, 253974052610591104⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S05G0B0.highPanels =
      [some ⟨⟨33, 100⟩, ⟨1695, 2048⟩, [⟨false, 37675783903061554⟩, ⟨false, 33244111708840405⟩, ⟨false, 29381084549901564⟩, ⟨false, 26010108933337493⟩, ⟨false, 23065231043850577⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S05G0B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G0B0.c
      ⟨⟨false, 4091614656914285302⟩, ⟨false, 4091614656914285302⟩⟩ ⟨⟨false, 20721944970071675073⟩, ⟨false, 20721944970071675073⟩⟩ ⟨⟨false, 253974052610591104⟩, ⟨false, 253974052610591104⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S05G0B0.highPanels =
      [some ⟨⟨1695, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11265704684249547⟩, ⟨false, 10969660818755992⟩, ⟨false, 10683911924861937⟩, ⟨false, 10407973549955369⟩, ⟨false, 10141460399499731⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S05G0B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ ⟨23161329, 40000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨17391, 50000⟩ ⟨67391, 100000⟩ supTailN15To19S05G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨33, 100⟩, [(⟨false, 71851510942461440⟩, ⟨false, 187857991297791979⟩), (⟨false, 72287808427064168⟩, ⟨false, 183226124566516680⟩), (⟨false, 72556711689195565⟩, ⟨false, 178885541080549822⟩), (⟨false, 72688053796486333⟩, ⟨false, 174810944820273565⟩), (⟨false, 72727353702268244⟩, ⟨false, 170979596243568164⟩)]⟩]
      [some ⟨⟨33, 100⟩, ⟨1695, 2048⟩, [⟨false, 37675783903061554⟩, ⟨false, 33244111708840405⟩, ⟨false, 29381084549901564⟩, ⟨false, 26010108933337493⟩, ⟨false, 23065231043850577⟩]⟩,
      some ⟨⟨1695, 2048⟩, ⟨1023, 1024⟩, [⟨false, 11265704684249547⟩, ⟨false, 10969660818755992⟩, ⟨false, 10683911924861937⟩, ⟨false, 10407973549955369⟩, ⟨false, 10141460399499731⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S05G0B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ ⟨23161329, 40000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4697119482053788241⟩ ⟨17391, 50000⟩ ⟨67391, 100000⟩ supTailN15To19S05G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S05G0B0_bds supTailN15To19Sl01_a0_eq supTailN15To19Sl01_endN_eq supTailN15To19Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G0B0.c ⟨⟨false, 4091614656914285302⟩, ⟨false, 4091614656914285302⟩⟩ ⟨⟨false, 20721944970071675073⟩, ⟨false, 20721944970071675073⟩⟩ ⟨⟨false, 253974052610591104⟩, ⟨false, 253974052610591104⟩⟩ ⟨⟨false, 541121194250328000⟩, ⟨false, 541121194250328000⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S05G0B0.lowPanels)) (congrArg₂ List.append supTailN15To19S05G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G0B0.c ⟨⟨false, 4091614656914285302⟩, ⟨false, 4091614656914285302⟩⟩ ⟨⟨false, 20721944970071675073⟩, ⟨false, 20721944970071675073⟩⟩ ⟨⟨false, 253974052610591104⟩, ⟨false, 253974052610591104⟩⟩ ⟨⟨false, 541121194250328000⟩, ⟨false, 541121194250328000⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN15To19S05G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G0B0.c ⟨⟨false, 4091614656914285302⟩, ⟨false, 4091614656914285302⟩⟩ ⟨⟨false, 20721944970071675073⟩, ⟨false, 20721944970071675073⟩⟩ ⟨⟨false, 253974052610591104⟩, ⟨false, 253974052610591104⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S05G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S05G0B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G0B0.c ⟨⟨false, 4091614656914285302⟩, ⟨false, 4091614656914285302⟩⟩ ⟨⟨false, 20721944970071675073⟩, ⟨false, 20721944970071675073⟩⟩ ⟨⟨false, 253974052610591104⟩, ⟨false, 253974052610591104⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S05G0B0.highPanels)) (congrArg₂ List.append supTailN15To19S05G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G0B0.c ⟨⟨false, 4091614656914285302⟩, ⟨false, 4091614656914285302⟩⟩ ⟨⟨false, 20721944970071675073⟩, ⟨false, 20721944970071675073⟩⟩ ⟨⟨false, 253974052610591104⟩, ⟨false, 253974052610591104⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S05G0B0.highPanels))) = []))))))
    supTailN15To19S05G0B0_fin

private theorem supTailN15To19S05G0_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ ⟨23161329, 40000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4697119482053788241⟩ supTailN15To19S05G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S05G0_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S05G0B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S05G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN15To19S05G1_head :
    checkSupportHGroupHeader ⟨23, 8⟩ supTailN15To19S05G1 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S05G1B0_bds :
    computeSubcellBounds ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ ⟨23161329, 40000000⟩ ⟨false, 4697119482053788241⟩
      ⟨67391, 100000⟩ ⟨167391, 200000⟩ supTailN15To19S05G1B0 =
      some (⟨⟨false, 4247816776995960547⟩, ⟨false, 4247816776995960547⟩⟩, ⟨⟨false, 22037108148082778127⟩, ⟨false, 22037108148082778127⟩⟩, ⟨⟨false, 250167002921874007⟩, ⟨false, 250167002921874007⟩⟩, ⟨⟨false, 537050200085310893⟩, ⟨false, 537050200085310893⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S05G1B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G1B0.c
      ⟨⟨false, 4247816776995960547⟩, ⟨false, 4247816776995960547⟩⟩ ⟨⟨false, 22037108148082778127⟩, ⟨false, 22037108148082778127⟩⟩ ⟨⟨false, 250167002921874007⟩, ⟨false, 250167002921874007⟩⟩ ⟨⟨false, 537050200085310893⟩, ⟨false, 537050200085310893⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S05G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 67163392326443737⟩, ⟨false, 192764559511656675⟩), (⟨false, 67267732372012705⟩, ⟨false, 188015450392237156⟩), (⟨false, 67200033295611207⟩, ⟨false, 183564597445352365⟩), (⟨false, 66990307170595164⟩, ⟨false, 179386144023269376⟩), (⟨false, 66683981176145878⟩, ⟨false, 175456811770859120⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S05G1B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G1B0.c
      ⟨⟨false, 4247816776995960547⟩, ⟨false, 4247816776995960547⟩⟩ ⟨⟨false, 22037108148082778127⟩, ⟨false, 22037108148082778127⟩⟩ ⟨⟨false, 250167002921874007⟩, ⟨false, 250167002921874007⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S05G1B0.highPanels =
      [some ⟨⟨17, 50⟩, ⟨7113, 8192⟩, [⟨false, 46295506217040071⟩, ⟨false, 41526654470308533⟩, ⟨false, 37320868076606407⟩, ⟨false, 33605926371127570⟩, ⟨false, 30320554774345723⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S05G1B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G1B0.c
      ⟨⟨false, 4247816776995960547⟩, ⟨false, 4247816776995960547⟩⟩ ⟨⟨false, 22037108148082778127⟩, ⟨false, 22037108148082778127⟩⟩ ⟨⟨false, 250167002921874007⟩, ⟨false, 250167002921874007⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S05G1B0.highPanels =
      [some ⟨⟨7113, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7966833258330192⟩, ⟨false, 7848248951039021⟩, ⟨false, 7731881494649434⟩, ⟨false, 7617685546803188⟩, ⟨false, 7505616730799908⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S05G1B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ ⟨23161329, 40000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨67391, 100000⟩ ⟨167391, 200000⟩ supTailN15To19S05G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨17, 50⟩, [(⟨false, 67163392326443737⟩, ⟨false, 192764559511656675⟩), (⟨false, 67267732372012705⟩, ⟨false, 188015450392237156⟩), (⟨false, 67200033295611207⟩, ⟨false, 183564597445352365⟩), (⟨false, 66990307170595164⟩, ⟨false, 179386144023269376⟩), (⟨false, 66683981176145878⟩, ⟨false, 175456811770859120⟩)]⟩]
      [some ⟨⟨17, 50⟩, ⟨7113, 8192⟩, [⟨false, 46295506217040071⟩, ⟨false, 41526654470308533⟩, ⟨false, 37320868076606407⟩, ⟨false, 33605926371127570⟩, ⟨false, 30320554774345723⟩]⟩,
      some ⟨⟨7113, 8192⟩, ⟨1023, 1024⟩, [⟨false, 7966833258330192⟩, ⟨false, 7848248951039021⟩, ⟨false, 7731881494649434⟩, ⟨false, 7617685546803188⟩, ⟨false, 7505616730799908⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S05G1B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ ⟨23161329, 40000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4697119482053788241⟩ ⟨67391, 100000⟩ ⟨167391, 200000⟩ supTailN15To19S05G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S05G1B0_bds supTailN15To19Sl01_a0_eq supTailN15To19Sl01_endN_eq supTailN15To19Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G1B0.c ⟨⟨false, 4247816776995960547⟩, ⟨false, 4247816776995960547⟩⟩ ⟨⟨false, 22037108148082778127⟩, ⟨false, 22037108148082778127⟩⟩ ⟨⟨false, 250167002921874007⟩, ⟨false, 250167002921874007⟩⟩ ⟨⟨false, 537050200085310893⟩, ⟨false, 537050200085310893⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S05G1B0.lowPanels)) (congrArg₂ List.append supTailN15To19S05G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G1B0.c ⟨⟨false, 4247816776995960547⟩, ⟨false, 4247816776995960547⟩⟩ ⟨⟨false, 22037108148082778127⟩, ⟨false, 22037108148082778127⟩⟩ ⟨⟨false, 250167002921874007⟩, ⟨false, 250167002921874007⟩⟩ ⟨⟨false, 537050200085310893⟩, ⟨false, 537050200085310893⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supTailN15To19S05G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G1B0.c ⟨⟨false, 4247816776995960547⟩, ⟨false, 4247816776995960547⟩⟩ ⟨⟨false, 22037108148082778127⟩, ⟨false, 22037108148082778127⟩⟩ ⟨⟨false, 250167002921874007⟩, ⟨false, 250167002921874007⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S05G1B0.highPanels)) (congrArg₂ List.append supTailN15To19S05G1B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G1B0.c ⟨⟨false, 4247816776995960547⟩, ⟨false, 4247816776995960547⟩⟩ ⟨⟨false, 22037108148082778127⟩, ⟨false, 22037108148082778127⟩⟩ ⟨⟨false, 250167002921874007⟩, ⟨false, 250167002921874007⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S05G1B0.highPanels)) (congrArg₂ List.append supTailN15To19S05G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G1B0.c ⟨⟨false, 4247816776995960547⟩, ⟨false, 4247816776995960547⟩⟩ ⟨⟨false, 22037108148082778127⟩, ⟨false, 22037108148082778127⟩⟩ ⟨⟨false, 250167002921874007⟩, ⟨false, 250167002921874007⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S05G1B0.highPanels))) = []))))))
    supTailN15To19S05G1B0_fin

private theorem supTailN15To19S05G1_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ ⟨23161329, 40000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4697119482053788241⟩ supTailN15To19S05G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S05G1_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S05G1B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S05G1B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supTailN15To19S05G2_head :
    checkSupportHGroupHeader ⟨23, 8⟩ supTailN15To19S05G2 = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S05G2B0_bds :
    computeSubcellBounds ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ ⟨23161329, 40000000⟩ ⟨false, 4697119482053788241⟩
      ⟨167391, 200000⟩ ⟨1, 1⟩ supTailN15To19S05G2B0 =
      some (⟨⟨false, 4341415851269915958⟩, ⟨false, 4341415851269915958⟩⟩, ⟨⟨false, 22291531412733278058⟩, ⟨false, 22291531412733278058⟩⟩, ⟨⟨false, 242277849811036982⟩, ⟨false, 242277849811036982⟩⟩, ⟨⟨false, 528514279028535287⟩, ⟨false, 528514279028535287⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S05G2B0_low0 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G2B0.c
      ⟨⟨false, 4341415851269915958⟩, ⟨false, 4341415851269915958⟩⟩ ⟨⟨false, 22291531412733278058⟩, ⟨false, 22291531412733278058⟩⟩ ⟨⟨false, 242277849811036982⟩, ⟨false, 242277849811036982⟩⟩ ⟨⟨false, 528514279028535287⟩, ⟨false, 528514279028535287⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S05G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨1043, 5120⟩, [(⟨false, 22037455922723215⟩, ⟨false, 167287336734977564⟩), (⟨false, 22844873852641520⟩, ⟨false, 164997852773299018⟩), (⟨false, 23593869662729236⟩, ⟨false, 162773495563056690⟩), (⟨false, 24287786614504757⟩, ⟨false, 160612449214210515⟩), (⟨false, 24929821423896974⟩, ⟨false, 158512104318866383⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S05G2B0_low1 :
    evalSupportLowChunk16 [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G2B0.c
      ⟨⟨false, 4341415851269915958⟩, ⟨false, 4341415851269915958⟩⟩ ⟨⟨false, 22291531412733278058⟩, ⟨false, 22291531412733278058⟩⟩ ⟨⟨false, 242277849811036982⟩, ⟨false, 242277849811036982⟩⟩ ⟨⟨false, 528514279028535287⟩, ⟨false, 528514279028535287⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S05G2B0.lowPanels =
      [some ⟨⟨1043, 5120⟩, ⟨7, 20⟩, [(⟨false, 40563743075377519⟩, ⟨false, 30491699048020249⟩), (⟨false, 39614141047063464⟩, ⟨false, 27901204206020125⟩), (⟨false, 38555737957600877⟩, ⟨false, 25549835299754614⟩), (⟨false, 37415413958523075⟩, ⟨false, 23413691682314669⟩), (⟨false, 36215937143227703⟩, ⟨false, 21471435402325679⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S05G2B0_high0 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G2B0.c
      ⟨⟨false, 4341415851269915958⟩, ⟨false, 4341415851269915958⟩⟩ ⟨⟨false, 22291531412733278058⟩, ⟨false, 22291531412733278058⟩⟩ ⟨⟨false, 242277849811036982⟩, ⟨false, 242277849811036982⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supTailN15To19S05G2B0.highPanels =
      [some ⟨⟨7, 20⟩, ⟨5727, 8192⟩, [⟨false, 31349708360422456⟩, ⟨false, 27517181431674978⟩, ⟨false, 24162507472205419⟩, ⟨false, 21225221552558202⟩, ⟨false, 18652602623461644⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S05G2B0_high1 :
    evalSupportHighChunk16 [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G2B0.c
      ⟨⟨false, 4341415851269915958⟩, ⟨false, 4341415851269915958⟩⟩ ⟨⟨false, 22291531412733278058⟩, ⟨false, 22291531412733278058⟩⟩ ⟨⟨false, 242277849811036982⟩, ⟨false, 242277849811036982⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supTailN15To19S05G2B0.highPanels =
      [some ⟨⟨5727, 8192⟩, ⟨1023, 1024⟩, [⟨false, 22741219198265717⟩, ⟨false, 21647816956034310⟩, ⟨false, 20626625139822932⟩, ⟨false, 19673940593136922⟩, ⟨false, 18782931664476814⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supTailN15To19S05G2B0_fin :
    checkSupportSubcellHeaderAndFinish [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ ⟨23161329, 40000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨167391, 200000⟩ ⟨1, 1⟩ supTailN15To19S05G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨1043, 5120⟩, [(⟨false, 22037455922723215⟩, ⟨false, 167287336734977564⟩), (⟨false, 22844873852641520⟩, ⟨false, 164997852773299018⟩), (⟨false, 23593869662729236⟩, ⟨false, 162773495563056690⟩), (⟨false, 24287786614504757⟩, ⟨false, 160612449214210515⟩), (⟨false, 24929821423896974⟩, ⟨false, 158512104318866383⟩)]⟩,
      some ⟨⟨1043, 5120⟩, ⟨7, 20⟩, [(⟨false, 40563743075377519⟩, ⟨false, 30491699048020249⟩), (⟨false, 39614141047063464⟩, ⟨false, 27901204206020125⟩), (⟨false, 38555737957600877⟩, ⟨false, 25549835299754614⟩), (⟨false, 37415413958523075⟩, ⟨false, 23413691682314669⟩), (⟨false, 36215937143227703⟩, ⟨false, 21471435402325679⟩)]⟩]
      [some ⟨⟨7, 20⟩, ⟨5727, 8192⟩, [⟨false, 31349708360422456⟩, ⟨false, 27517181431674978⟩, ⟨false, 24162507472205419⟩, ⟨false, 21225221552558202⟩, ⟨false, 18652602623461644⟩]⟩,
      some ⟨⟨5727, 8192⟩, ⟨1023, 1024⟩, [⟨false, 22741219198265717⟩, ⟨false, 21647816956034310⟩, ⟨false, 20626625139822932⟩, ⟨false, 19673940593136922⟩, ⟨false, 18782931664476814⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supTailN15To19S05G2B0_ok :
    checkSupportSubcellSpec [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ ⟨23161329, 40000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4697119482053788241⟩ ⟨167391, 200000⟩ ⟨1, 1⟩ supTailN15To19S05G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supTailN15To19S05G2B0_bds supTailN15To19Sl01_a0_eq supTailN15To19Sl01_endN_eq supTailN15To19Sl01_endH_eq
    (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G2B0.c ⟨⟨false, 4341415851269915958⟩, ⟨false, 4341415851269915958⟩⟩ ⟨⟨false, 22291531412733278058⟩, ⟨false, 22291531412733278058⟩⟩ ⟨⟨false, 242277849811036982⟩, ⟨false, 242277849811036982⟩⟩ ⟨⟨false, 528514279028535287⟩, ⟨false, 528514279028535287⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S05G2B0.lowPanels)) (congrArg₂ List.append supTailN15To19S05G2B0_low0 (Eq.trans (evalSupportLowChunks_step [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G2B0.c ⟨⟨false, 4341415851269915958⟩, ⟨false, 4341415851269915958⟩⟩ ⟨⟨false, 22291531412733278058⟩, ⟨false, 22291531412733278058⟩⟩ ⟨⟨false, 242277849811036982⟩, ⟨false, 242277849811036982⟩⟩ ⟨⟨false, 528514279028535287⟩, ⟨false, 528514279028535287⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S05G2B0.lowPanels)) (congrArg₂ List.append supTailN15To19S05G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G2B0.c ⟨⟨false, 4341415851269915958⟩, ⟨false, 4341415851269915958⟩⟩ ⟨⟨false, 22291531412733278058⟩, ⟨false, 22291531412733278058⟩⟩ ⟨⟨false, 242277849811036982⟩, ⟨false, 242277849811036982⟩⟩ ⟨⟨false, 528514279028535287⟩, ⟨false, 528514279028535287⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S05G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G2B0.c ⟨⟨false, 4341415851269915958⟩, ⟨false, 4341415851269915958⟩⟩ ⟨⟨false, 22291531412733278058⟩, ⟨false, 22291531412733278058⟩⟩ ⟨⟨false, 242277849811036982⟩, ⟨false, 242277849811036982⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supTailN15To19S05G2B0.highPanels)) (congrArg₂ List.append supTailN15To19S05G2B0_high0 (Eq.trans (evalSupportHighChunks_step [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G2B0.c ⟨⟨false, 4341415851269915958⟩, ⟨false, 4341415851269915958⟩⟩ ⟨⟨false, 22291531412733278058⟩, ⟨false, 22291531412733278058⟩⟩ ⟨⟨false, 242277849811036982⟩, ⟨false, 242277849811036982⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supTailN15To19S05G2B0.highPanels)) (congrArg₂ List.append supTailN15To19S05G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ supTailN15To19S05G2B0.c ⟨⟨false, 4341415851269915958⟩, ⟨false, 4341415851269915958⟩⟩ ⟨⟨false, 22291531412733278058⟩, ⟨false, 22291531412733278058⟩⟩ ⟨⟨false, 242277849811036982⟩, ⟨false, 242277849811036982⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supTailN15To19S05G2B0.highPanels))) = []))))))
    supTailN15To19S05G2B0_fin

private theorem supTailN15To19S05G2_ok :
    checkSupportHGroupSpec [15, 16, 17, 18, 19] ⟨421, 160⟩ ⟨23, 8⟩ ⟨33, 4⟩ ⟨23161329, 40000000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 4697119482053788241⟩ supTailN15To19S05G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supTailN15To19S05G2_head ?_
  intro sc hsc
  change sc ∈ [supTailN15To19S05G2B0] at hsc
  cases hsc with
  | head => exact supTailN15To19S05G2B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supTailN15To19Strip05_ok :
    checkSupportStripSpec [15, 16, 17, 18, 19] ⟨1, 1024⟩ ⟨4097, 10000⟩ supTailN15To19Strip05 = true := by
  refine checkSupportStripSpec_of_hGroups supTailN15To19Strip05_head supTailN15To19Strip05_dbase ?_
  intro grp hgrp
  change grp ∈ [supTailN15To19S05G0, supTailN15To19S05G1, supTailN15To19S05G2] at hgrp
  cases hgrp with
  | head => exact supTailN15To19S05G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supTailN15To19S05G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supTailN15To19S05G2_ok
      | tail _ hgrp =>
        nomatch hgrp

end BerryEsseen
