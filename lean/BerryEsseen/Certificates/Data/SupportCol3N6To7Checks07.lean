module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Data

/-!
# Bounded-Support Prawitz Cover `6 ≤ n ≤ 7` on `[237/200, 7361/4000]` — Kernel Verification (Slice 07)
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N6To7Sl07_a0_eq : DInterval.profileA0Checked = some ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Sl07_endN_eq : endpointNUpperChecked ⟨1, 1024⟩ = some ⟨false, 1127627015668803⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Sl07_endH_eq : endpointHUpperChecked ⟨1, 1024⟩ = some ⟨false, 550880233697⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip24_dbase :
    computeStripDBaseHi supCol3N6To7Strip24.rhoLo supCol3N6To7Strip24.rhoHi supCol3N6To7Strip24.R
      supCol3N6To7Strip24.bRhoHiHi supCol3N6To7Strip24.bRhoLoHi supCol3N6To7Strip24.sRhoLo = some ⟨false, 2920734498723639987⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip24_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip24 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S24G0_head :
    checkSupportHGroupHeader ⟨17, 10⟩ supCol3N6To7S24G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S24G0B0_bds :
    computeSubcellBounds ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩ ⟨false, 2920734498723639987⟩
      ⟨58823, 100000⟩ ⟨158823, 200000⟩ supCol3N6To7S24G0B0 =
      some (⟨⟨false, 2875518818462506147⟩, ⟨false, 2875518818462506147⟩⟩, ⟨⟨false, 5124193946882381950⟩, ⟨false, 5124193946882381950⟩⟩, ⟨⟨false, 71097264602260942⟩, ⟨false, 71097264602260942⟩⟩, ⟨⟨false, 286303275005141720⟩, ⟨false, 286303275005141720⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G0B0.c
      ⟨⟨false, 2875518818462506147⟩, ⟨false, 2875518818462506147⟩⟩ ⟨⟨false, 5124193946882381950⟩, ⟨false, 5124193946882381950⟩⟩ ⟨⟨false, 71097264602260942⟩, ⟨false, 71097264602260942⟩⟩ ⟨⟨false, 286303275005141720⟩, ⟨false, 286303275005141720⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S24G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 53468037712134021⟩, ⟨false, 205112898501026905⟩), (⟨false, 52524806524114961⟩, ⟨false, 193018726512186985⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G0B0.c
      ⟨⟨false, 2875518818462506147⟩, ⟨false, 2875518818462506147⟩⟩ ⟨⟨false, 5124193946882381950⟩, ⟨false, 5124193946882381950⟩⟩ ⟨⟨false, 71097264602260942⟩, ⟨false, 71097264602260942⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S24G0B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨1237, 1536⟩, [⟨false, 29341012171514481⟩, ⟨false, 21487982396270609⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G0B0.c
      ⟨⟨false, 2875518818462506147⟩, ⟨false, 2875518818462506147⟩⟩ ⟨⟨false, 5124193946882381950⟩, ⟨false, 5124193946882381950⟩⟩ ⟨⟨false, 71097264602260942⟩, ⟨false, 71097264602260942⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S24G0B0.highPanels =
      [some ⟨⟨1237, 1536⟩, ⟨1023, 1024⟩, [⟨false, 14721739218373627⟩, ⟨false, 13827109055501683⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨58823, 100000⟩ ⟨158823, 200000⟩ supCol3N6To7S24G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨37, 100⟩, [(⟨false, 53468037712134021⟩, ⟨false, 205112898501026905⟩), (⟨false, 52524806524114961⟩, ⟨false, 193018726512186985⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨1237, 1536⟩, [⟨false, 29341012171514481⟩, ⟨false, 21487982396270609⟩]⟩,
      some ⟨⟨1237, 1536⟩, ⟨1023, 1024⟩, [⟨false, 14721739218373627⟩, ⟨false, 13827109055501683⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S24G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2920734498723639987⟩ ⟨58823, 100000⟩ ⟨158823, 200000⟩ supCol3N6To7S24G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S24G0B0_bds supCol3N6To7Sl07_a0_eq supCol3N6To7Sl07_endN_eq supCol3N6To7Sl07_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G0B0.c ⟨⟨false, 2875518818462506147⟩, ⟨false, 2875518818462506147⟩⟩ ⟨⟨false, 5124193946882381950⟩, ⟨false, 5124193946882381950⟩⟩ ⟨⟨false, 71097264602260942⟩, ⟨false, 71097264602260942⟩⟩ ⟨⟨false, 286303275005141720⟩, ⟨false, 286303275005141720⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S24G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S24G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G0B0.c ⟨⟨false, 2875518818462506147⟩, ⟨false, 2875518818462506147⟩⟩ ⟨⟨false, 5124193946882381950⟩, ⟨false, 5124193946882381950⟩⟩ ⟨⟨false, 71097264602260942⟩, ⟨false, 71097264602260942⟩⟩ ⟨⟨false, 286303275005141720⟩, ⟨false, 286303275005141720⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N6To7S24G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G0B0.c ⟨⟨false, 2875518818462506147⟩, ⟨false, 2875518818462506147⟩⟩ ⟨⟨false, 5124193946882381950⟩, ⟨false, 5124193946882381950⟩⟩ ⟨⟨false, 71097264602260942⟩, ⟨false, 71097264602260942⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S24G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S24G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G0B0.c ⟨⟨false, 2875518818462506147⟩, ⟨false, 2875518818462506147⟩⟩ ⟨⟨false, 5124193946882381950⟩, ⟨false, 5124193946882381950⟩⟩ ⟨⟨false, 71097264602260942⟩, ⟨false, 71097264602260942⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S24G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S24G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G0B0.c ⟨⟨false, 2875518818462506147⟩, ⟨false, 2875518818462506147⟩⟩ ⟨⟨false, 5124193946882381950⟩, ⟨false, 5124193946882381950⟩⟩ ⟨⟨false, 71097264602260942⟩, ⟨false, 71097264602260942⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S24G0B0.highPanels))) = []))))))
    supCol3N6To7S24G0B0_fin

private theorem supCol3N6To7S24G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2920734498723639987⟩ supCol3N6To7S24G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S24G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S24G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S24G0B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N6To7S24G1_head :
    checkSupportHGroupHeader ⟨17, 10⟩ supCol3N6To7S24G1 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S24G1B0_bds :
    computeSubcellBounds ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩ ⟨false, 2920734498723639987⟩
      ⟨158823, 200000⟩ ⟨676469, 800000⟩ supCol3N6To7S24G1B0 =
      some (⟨⟨false, 2895473305866664859⟩, ⟨false, 2895473305866664859⟩⟩, ⟨⟨false, 5160639998354371880⟩, ⟨false, 5160639998354371880⟩⟩, ⟨⟨false, 55654349265352433⟩, ⟨false, 55654349265352433⟩⟩, ⟨⟨false, 253308302455575064⟩, ⟨false, 253308302455575064⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G1B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B0.c
      ⟨⟨false, 2895473305866664859⟩, ⟨false, 2895473305866664859⟩⟩ ⟨⟨false, 5160639998354371880⟩, ⟨false, 5160639998354371880⟩⟩ ⟨⟨false, 55654349265352433⟩, ⟨false, 55654349265352433⟩⟩ ⟨⟨false, 253308302455575064⟩, ⟨false, 253308302455575064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S24G1B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 50702010714094038⟩, ⟨false, 207494653165728774⟩), (⟨false, 49984778715414045⟩, ⟨false, 195196923362397010⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G1B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B0.c
      ⟨⟨false, 2895473305866664859⟩, ⟨false, 2895473305866664859⟩⟩ ⟨⟨false, 5160639998354371880⟩, ⟨false, 5160639998354371880⟩⟩ ⟨⟨false, 55654349265352433⟩, ⟨false, 55654349265352433⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S24G1B0.highPanels =
      [some ⟨⟨19, 50⟩, ⟨929, 1152⟩, [⟨false, 28269223563613037⟩, ⟨false, 20653824782640216⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G1B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B0.c
      ⟨⟨false, 2895473305866664859⟩, ⟨false, 2895473305866664859⟩⟩ ⟨⟨false, 5160639998354371880⟩, ⟨false, 5160639998354371880⟩⟩ ⟨⟨false, 55654349265352433⟩, ⟨false, 55654349265352433⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S24G1B0.highPanels =
      [some ⟨⟨929, 1152⟩, ⟨1023, 1024⟩, [⟨false, 14493237305679446⟩, ⟨false, 13601095520726782⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G1B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨158823, 200000⟩ ⟨676469, 800000⟩ supCol3N6To7S24G1B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 50702010714094038⟩, ⟨false, 207494653165728774⟩), (⟨false, 49984778715414045⟩, ⟨false, 195196923362397010⟩)]⟩]
      [some ⟨⟨19, 50⟩, ⟨929, 1152⟩, [⟨false, 28269223563613037⟩, ⟨false, 20653824782640216⟩]⟩,
      some ⟨⟨929, 1152⟩, ⟨1023, 1024⟩, [⟨false, 14493237305679446⟩, ⟨false, 13601095520726782⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S24G1B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2920734498723639987⟩ ⟨158823, 200000⟩ ⟨676469, 800000⟩ supCol3N6To7S24G1B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S24G1B0_bds supCol3N6To7Sl07_a0_eq supCol3N6To7Sl07_endN_eq supCol3N6To7Sl07_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B0.c ⟨⟨false, 2895473305866664859⟩, ⟨false, 2895473305866664859⟩⟩ ⟨⟨false, 5160639998354371880⟩, ⟨false, 5160639998354371880⟩⟩ ⟨⟨false, 55654349265352433⟩, ⟨false, 55654349265352433⟩⟩ ⟨⟨false, 253308302455575064⟩, ⟨false, 253308302455575064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S24G1B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S24G1B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B0.c ⟨⟨false, 2895473305866664859⟩, ⟨false, 2895473305866664859⟩⟩ ⟨⟨false, 5160639998354371880⟩, ⟨false, 5160639998354371880⟩⟩ ⟨⟨false, 55654349265352433⟩, ⟨false, 55654349265352433⟩⟩ ⟨⟨false, 253308302455575064⟩, ⟨false, 253308302455575064⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N6To7S24G1B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B0.c ⟨⟨false, 2895473305866664859⟩, ⟨false, 2895473305866664859⟩⟩ ⟨⟨false, 5160639998354371880⟩, ⟨false, 5160639998354371880⟩⟩ ⟨⟨false, 55654349265352433⟩, ⟨false, 55654349265352433⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S24G1B0.highPanels)) (congrArg₂ List.append supCol3N6To7S24G1B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B0.c ⟨⟨false, 2895473305866664859⟩, ⟨false, 2895473305866664859⟩⟩ ⟨⟨false, 5160639998354371880⟩, ⟨false, 5160639998354371880⟩⟩ ⟨⟨false, 55654349265352433⟩, ⟨false, 55654349265352433⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S24G1B0.highPanels)) (congrArg₂ List.append supCol3N6To7S24G1B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B0.c ⟨⟨false, 2895473305866664859⟩, ⟨false, 2895473305866664859⟩⟩ ⟨⟨false, 5160639998354371880⟩, ⟨false, 5160639998354371880⟩⟩ ⟨⟨false, 55654349265352433⟩, ⟨false, 55654349265352433⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S24G1B0.highPanels))) = []))))))
    supCol3N6To7S24G1B0_fin

private theorem supCol3N6To7S24G1B1_bds :
    computeSubcellBounds ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩ ⟨false, 2920734498723639987⟩
      ⟨158823, 200000⟩ ⟨676469, 800000⟩ supCol3N6To7S24G1B1 =
      some (⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩, ⟨⟨false, 5088703654534057609⟩, ⟨false, 5088703654534057609⟩⟩, ⟨⟨false, 64443096848682476⟩, ⟨false, 64443096848682476⟩⟩, ⟨⟨false, 272576286900213973⟩, ⟨false, 272576286900213973⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G1B1_low0 :
    evalSupportLowChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B1.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5088703654534057609⟩, ⟨false, 5088703654534057609⟩⟩ ⟨⟨false, 64443096848682476⟩, ⟨false, 64443096848682476⟩⟩ ⟨⟨false, 272576286900213973⟩, ⟨false, 272576286900213973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S24G1B1.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨7771, 25600⟩, [(⟨false, 36362016261754744⟩, ⟨false, 199361343012606413⟩), (⟨false, 37253969321700727⟩, ⟨false, 189268630196579302⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G1B1_low1 :
    evalSupportLowChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B1.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5088703654534057609⟩, ⟨false, 5088703654534057609⟩⟩ ⟨⟨false, 64443096848682476⟩, ⟨false, 64443096848682476⟩⟩ ⟨⟨false, 272576286900213973⟩, ⟨false, 272576286900213973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S24G1B1.lowPanels =
      [some ⟨⟨7771, 25600⟩, ⟨37, 100⟩, [(⟨false, 12302127895376210⟩, ⟨false, 7239602196579231⟩), (⟨false, 10488425230115144⟩, ⟨false, 5200539281746181⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G1B1_high0 :
    evalSupportHighChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B1.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5088703654534057609⟩, ⟨false, 5088703654534057609⟩⟩ ⟨⟨false, 64443096848682476⟩, ⟨false, 64443096848682476⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S24G1B1.highPanels =
      [some ⟨⟨37, 100⟩, ⟨3701, 4608⟩, [⟨false, 31594119296050893⟩, ⟨false, 23348843507283427⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G1B1_high1 :
    evalSupportHighChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B1.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5088703654534057609⟩, ⟨false, 5088703654534057609⟩⟩ ⟨⟨false, 64443096848682476⟩, ⟨false, 64443096848682476⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S24G1B1.highPanels =
      [some ⟨⟨3701, 4608⟩, ⟨1023, 1024⟩, [⟨false, 15480968714642107⟩, ⟨false, 14601184871812683⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G1B1_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨158823, 200000⟩ ⟨676469, 800000⟩ supCol3N6To7S24G1B1 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨7771, 25600⟩, [(⟨false, 36362016261754744⟩, ⟨false, 199361343012606413⟩), (⟨false, 37253969321700727⟩, ⟨false, 189268630196579302⟩)]⟩,
      some ⟨⟨7771, 25600⟩, ⟨37, 100⟩, [(⟨false, 12302127895376210⟩, ⟨false, 7239602196579231⟩), (⟨false, 10488425230115144⟩, ⟨false, 5200539281746181⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨3701, 4608⟩, [⟨false, 31594119296050893⟩, ⟨false, 23348843507283427⟩]⟩,
      some ⟨⟨3701, 4608⟩, ⟨1023, 1024⟩, [⟨false, 15480968714642107⟩, ⟨false, 14601184871812683⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S24G1B1_ok :
    checkSupportSubcellSpec [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2920734498723639987⟩ ⟨158823, 200000⟩ ⟨676469, 800000⟩ supCol3N6To7S24G1B1 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S24G1B1_bds supCol3N6To7Sl07_a0_eq supCol3N6To7Sl07_endN_eq supCol3N6To7Sl07_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B1.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5088703654534057609⟩, ⟨false, 5088703654534057609⟩⟩ ⟨⟨false, 64443096848682476⟩, ⟨false, 64443096848682476⟩⟩ ⟨⟨false, 272576286900213973⟩, ⟨false, 272576286900213973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S24G1B1.lowPanels)) (congrArg₂ List.append supCol3N6To7S24G1B1_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B1.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5088703654534057609⟩, ⟨false, 5088703654534057609⟩⟩ ⟨⟨false, 64443096848682476⟩, ⟨false, 64443096848682476⟩⟩ ⟨⟨false, 272576286900213973⟩, ⟨false, 272576286900213973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S24G1B1.lowPanels)) (congrArg₂ List.append supCol3N6To7S24G1B1_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B1.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5088703654534057609⟩, ⟨false, 5088703654534057609⟩⟩ ⟨⟨false, 64443096848682476⟩, ⟨false, 64443096848682476⟩⟩ ⟨⟨false, 272576286900213973⟩, ⟨false, 272576286900213973⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S24G1B1.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B1.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5088703654534057609⟩, ⟨false, 5088703654534057609⟩⟩ ⟨⟨false, 64443096848682476⟩, ⟨false, 64443096848682476⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S24G1B1.highPanels)) (congrArg₂ List.append supCol3N6To7S24G1B1_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B1.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5088703654534057609⟩, ⟨false, 5088703654534057609⟩⟩ ⟨⟨false, 64443096848682476⟩, ⟨false, 64443096848682476⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S24G1B1.highPanels)) (congrArg₂ List.append supCol3N6To7S24G1B1_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B1.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5088703654534057609⟩, ⟨false, 5088703654534057609⟩⟩ ⟨⟨false, 64443096848682476⟩, ⟨false, 64443096848682476⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S24G1B1.highPanels))) = []))))))
    supCol3N6To7S24G1B1_fin

private theorem supCol3N6To7S24G1B2_bds :
    computeSubcellBounds ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩ ⟨false, 2920734498723639987⟩
      ⟨158823, 200000⟩ ⟨676469, 800000⟩ supCol3N6To7S24G1B2 =
      some (⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩, ⟨⟨false, 4808367842375300013⟩, ⟨false, 4808367842375300013⟩⟩, ⟨⟨false, 69515700511290597⟩, ⟨false, 69515700511290597⟩⟩, ⟨⟨false, 283100946708547969⟩, ⟨false, 283100946708547969⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G1B2_low0 :
    evalSupportLowChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B2.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4808367842375300013⟩, ⟨false, 4808367842375300013⟩⟩ ⟨⟨false, 69515700511290597⟩, ⟨false, 69515700511290597⟩⟩ ⟨⟨false, 283100946708547969⟩, ⟨false, 283100946708547969⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S24G1B2.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 27460702892722667⟩, ⟨false, 190003060092611994⟩), (⟨false, 28923778216964645⟩, ⟨false, 181846290479338839⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G1B2_low1 :
    evalSupportLowChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B2.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4808367842375300013⟩, ⟨false, 4808367842375300013⟩⟩ ⟨⟨false, 69515700511290597⟩, ⟨false, 69515700511290597⟩⟩ ⟨⟨false, 283100946708547969⟩, ⟨false, 283100946708547969⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S24G1B2.lowPanels =
      [some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 21799483461392005⟩, ⟨false, 16546269831434847⟩), (⟨false, 19267151276676145⟩, ⟨false, 12560916236395944⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G1B2_high0 :
    evalSupportHighChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B2.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4808367842375300013⟩, ⟨false, 4808367842375300013⟩⟩ ⟨⟨false, 69515700511290597⟩, ⟨false, 69515700511290597⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S24G1B2.highPanels =
      [some ⟨⟨37, 100⟩, ⟨331, 512⟩, [⟨false, 18506233648183072⟩, ⟨false, 12697949156921841⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G1B2_high1 :
    evalSupportHighChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B2.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4808367842375300013⟩, ⟨false, 4808367842375300013⟩⟩ ⟨⟨false, 69515700511290597⟩, ⟨false, 69515700511290597⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S24G1B2.highPanels =
      [some ⟨⟨331, 512⟩, ⟨1023, 1024⟩, [⟨false, 28050163680129987⟩, ⟨false, 24674957151216479⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G1B2_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨158823, 200000⟩ ⟨676469, 800000⟩ supCol3N6To7S24G1B2 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 27460702892722667⟩, ⟨false, 190003060092611994⟩), (⟨false, 28923778216964645⟩, ⟨false, 181846290479338839⟩)]⟩,
      some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 21799483461392005⟩, ⟨false, 16546269831434847⟩), (⟨false, 19267151276676145⟩, ⟨false, 12560916236395944⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨331, 512⟩, [⟨false, 18506233648183072⟩, ⟨false, 12697949156921841⟩]⟩,
      some ⟨⟨331, 512⟩, ⟨1023, 1024⟩, [⟨false, 28050163680129987⟩, ⟨false, 24674957151216479⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S24G1B2_ok :
    checkSupportSubcellSpec [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2920734498723639987⟩ ⟨158823, 200000⟩ ⟨676469, 800000⟩ supCol3N6To7S24G1B2 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S24G1B2_bds supCol3N6To7Sl07_a0_eq supCol3N6To7Sl07_endN_eq supCol3N6To7Sl07_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B2.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4808367842375300013⟩, ⟨false, 4808367842375300013⟩⟩ ⟨⟨false, 69515700511290597⟩, ⟨false, 69515700511290597⟩⟩ ⟨⟨false, 283100946708547969⟩, ⟨false, 283100946708547969⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S24G1B2.lowPanels)) (congrArg₂ List.append supCol3N6To7S24G1B2_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B2.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4808367842375300013⟩, ⟨false, 4808367842375300013⟩⟩ ⟨⟨false, 69515700511290597⟩, ⟨false, 69515700511290597⟩⟩ ⟨⟨false, 283100946708547969⟩, ⟨false, 283100946708547969⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S24G1B2.lowPanels)) (congrArg₂ List.append supCol3N6To7S24G1B2_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B2.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4808367842375300013⟩, ⟨false, 4808367842375300013⟩⟩ ⟨⟨false, 69515700511290597⟩, ⟨false, 69515700511290597⟩⟩ ⟨⟨false, 283100946708547969⟩, ⟨false, 283100946708547969⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S24G1B2.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B2.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4808367842375300013⟩, ⟨false, 4808367842375300013⟩⟩ ⟨⟨false, 69515700511290597⟩, ⟨false, 69515700511290597⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S24G1B2.highPanels)) (congrArg₂ List.append supCol3N6To7S24G1B2_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B2.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4808367842375300013⟩, ⟨false, 4808367842375300013⟩⟩ ⟨⟨false, 69515700511290597⟩, ⟨false, 69515700511290597⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S24G1B2.highPanels)) (congrArg₂ List.append supCol3N6To7S24G1B2_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B2.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4808367842375300013⟩, ⟨false, 4808367842375300013⟩⟩ ⟨⟨false, 69515700511290597⟩, ⟨false, 69515700511290597⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S24G1B2.highPanels))) = []))))))
    supCol3N6To7S24G1B2_fin

private theorem supCol3N6To7S24G1B3_bds :
    computeSubcellBounds ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩ ⟨false, 2920734498723639987⟩
      ⟨158823, 200000⟩ ⟨676469, 800000⟩ supCol3N6To7S24G1B3 =
      some (⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩, ⟨⟨false, 4554286448711112018⟩, ⟨false, 4554286448711112018⟩⟩, ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩, ⟨⟨false, 288230376151711746⟩, ⟨false, 288230376151711746⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G1B3_low0 :
    evalSupportLowChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B3.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4554286448711112018⟩, ⟨false, 4554286448711112018⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 288230376151711746⟩, ⟨false, 288230376151711746⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S24G1B3.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨5503, 25600⟩, [(⟨false, 18639203161715307⟩, ⟨false, 175293642756289318⟩), (⟨false, 20190123130316531⟩, ⟨false, 169390230147835685⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G1B3_low1 :
    evalSupportLowChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B3.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4554286448711112018⟩, ⟨false, 4554286448711112018⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 288230376151711746⟩, ⟨false, 288230376151711746⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S24G1B3.lowPanels =
      [some ⟨⟨5503, 25600⟩, ⟨37, 100⟩, [(⟨false, 30791922200616905⟩, ⟨false, 31234590978977740⟩), (⟨false, 28057910381568710⟩, ⟨false, 24993525099911879⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G1B3_high0 :
    evalSupportHighChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B3.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4554286448711112018⟩, ⟨false, 4554286448711112018⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S24G1B3.highPanels =
      [some ⟨⟨37, 100⟩, ⟨329, 512⟩, [⟨false, 18127853642427555⟩, ⟨false, 12361259976830714⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G1B3_high1 :
    evalSupportHighChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B3.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4554286448711112018⟩, ⟨false, 4554286448711112018⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S24G1B3.highPanels =
      [some ⟨⟨329, 512⟩, ⟨1023, 1024⟩, [⟨false, 28248018558811684⟩, ⟨false, 24812822975581912⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G1B3_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨158823, 200000⟩ ⟨676469, 800000⟩ supCol3N6To7S24G1B3 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨5503, 25600⟩, [(⟨false, 18639203161715307⟩, ⟨false, 175293642756289318⟩), (⟨false, 20190123130316531⟩, ⟨false, 169390230147835685⟩)]⟩,
      some ⟨⟨5503, 25600⟩, ⟨37, 100⟩, [(⟨false, 30791922200616905⟩, ⟨false, 31234590978977740⟩), (⟨false, 28057910381568710⟩, ⟨false, 24993525099911879⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨329, 512⟩, [⟨false, 18127853642427555⟩, ⟨false, 12361259976830714⟩]⟩,
      some ⟨⟨329, 512⟩, ⟨1023, 1024⟩, [⟨false, 28248018558811684⟩, ⟨false, 24812822975581912⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S24G1B3_ok :
    checkSupportSubcellSpec [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2920734498723639987⟩ ⟨158823, 200000⟩ ⟨676469, 800000⟩ supCol3N6To7S24G1B3 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S24G1B3_bds supCol3N6To7Sl07_a0_eq supCol3N6To7Sl07_endN_eq supCol3N6To7Sl07_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B3.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4554286448711112018⟩, ⟨false, 4554286448711112018⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 288230376151711746⟩, ⟨false, 288230376151711746⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S24G1B3.lowPanels)) (congrArg₂ List.append supCol3N6To7S24G1B3_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B3.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4554286448711112018⟩, ⟨false, 4554286448711112018⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 288230376151711746⟩, ⟨false, 288230376151711746⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S24G1B3.lowPanels)) (congrArg₂ List.append supCol3N6To7S24G1B3_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B3.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4554286448711112018⟩, ⟨false, 4554286448711112018⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 288230376151711746⟩, ⟨false, 288230376151711746⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S24G1B3.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B3.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4554286448711112018⟩, ⟨false, 4554286448711112018⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S24G1B3.highPanels)) (congrArg₂ List.append supCol3N6To7S24G1B3_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B3.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4554286448711112018⟩, ⟨false, 4554286448711112018⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S24G1B3.highPanels)) (congrArg₂ List.append supCol3N6To7S24G1B3_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G1B3.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 4554286448711112018⟩, ⟨false, 4554286448711112018⟩⟩ ⟨⟨false, 72057594037927937⟩, ⟨false, 72057594037927937⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S24G1B3.highPanels))) = []))))))
    supCol3N6To7S24G1B3_fin

private theorem supCol3N6To7S24G1_ok :
    checkSupportHGroupSpec [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2920734498723639987⟩ supCol3N6To7S24G1 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S24G1_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S24G1B0, supCol3N6To7S24G1B1, supCol3N6To7S24G1B2, supCol3N6To7S24G1B3] at hsc
  cases hsc with
  | head => exact supCol3N6To7S24G1B0_ok
  | tail _ hsc =>
    cases hsc with
    | head => exact supCol3N6To7S24G1B1_ok
    | tail _ hsc =>
      cases hsc with
      | head => exact supCol3N6To7S24G1B2_ok
      | tail _ hsc =>
        cases hsc with
        | head => exact supCol3N6To7S24G1B3_ok
        | tail _ hsc =>
          nomatch hsc

private theorem supCol3N6To7S24G2_head :
    checkSupportHGroupHeader ⟨17, 10⟩ supCol3N6To7S24G2 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S24G2B0_bds :
    computeSubcellBounds ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩ ⟨false, 2920734498723639987⟩
      ⟨676469, 800000⟩ ⟨358823, 400000⟩ supCol3N6To7S24G2B0 =
      some (⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩, ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩, ⟨⟨false, 69655158426337910⟩, ⟨false, 69655158426337910⟩⟩, ⟨⟨false, 283384773861479366⟩, ⟨false, 283384773861479366⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G2B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G2B0.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 69655158426337910⟩, ⟨false, 69655158426337910⟩⟩ ⟨⟨false, 283384773861479366⟩, ⟨false, 283384773861479366⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S24G2B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨617, 3200⟩, [(⟨false, 14269372563533266⟩, ⟨false, 165433100196337432⟩), (⟨false, 15665172722538506⟩, ⟨false, 160681642744193303⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G2B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G2B0.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 69655158426337910⟩, ⟨false, 69655158426337910⟩⟩ ⟨⟨false, 283384773861479366⟩, ⟨false, 283384773861479366⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S24G2B0.lowPanels =
      [some ⟨⟨617, 3200⟩, ⟨37, 100⟩, [(⟨false, 35299314689418240⟩, ⟨false, 41085870291737238⟩), (⟨false, 32731249700472094⟩, ⟨false, 33692275334058696⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G2B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G2B0.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 69655158426337910⟩, ⟨false, 69655158426337910⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S24G2B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨329, 512⟩, [⟨false, 18047466237598388⟩, ⟨false, 12295038172806153⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G2B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G2B0.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 69655158426337910⟩, ⟨false, 69655158426337910⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S24G2B0.highPanels =
      [some ⟨⟨329, 512⟩, ⟨1023, 1024⟩, [⟨false, 28248018558811684⟩, ⟨false, 24812822975581912⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G2B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨676469, 800000⟩ ⟨358823, 400000⟩ supCol3N6To7S24G2B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨617, 3200⟩, [(⟨false, 14269372563533266⟩, ⟨false, 165433100196337432⟩), (⟨false, 15665172722538506⟩, ⟨false, 160681642744193303⟩)]⟩,
      some ⟨⟨617, 3200⟩, ⟨37, 100⟩, [(⟨false, 35299314689418240⟩, ⟨false, 41085870291737238⟩), (⟨false, 32731249700472094⟩, ⟨false, 33692275334058696⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨329, 512⟩, [⟨false, 18047466237598388⟩, ⟨false, 12295038172806153⟩]⟩,
      some ⟨⟨329, 512⟩, ⟨1023, 1024⟩, [⟨false, 28248018558811684⟩, ⟨false, 24812822975581912⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S24G2B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2920734498723639987⟩ ⟨676469, 800000⟩ ⟨358823, 400000⟩ supCol3N6To7S24G2B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S24G2B0_bds supCol3N6To7Sl07_a0_eq supCol3N6To7Sl07_endN_eq supCol3N6To7Sl07_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G2B0.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 69655158426337910⟩, ⟨false, 69655158426337910⟩⟩ ⟨⟨false, 283384773861479366⟩, ⟨false, 283384773861479366⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S24G2B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S24G2B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G2B0.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 69655158426337910⟩, ⟨false, 69655158426337910⟩⟩ ⟨⟨false, 283384773861479366⟩, ⟨false, 283384773861479366⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S24G2B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S24G2B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G2B0.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 69655158426337910⟩, ⟨false, 69655158426337910⟩⟩ ⟨⟨false, 283384773861479366⟩, ⟨false, 283384773861479366⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S24G2B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G2B0.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 69655158426337910⟩, ⟨false, 69655158426337910⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S24G2B0.highPanels)) (congrArg₂ List.append supCol3N6To7S24G2B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G2B0.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 69655158426337910⟩, ⟨false, 69655158426337910⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S24G2B0.highPanels)) (congrArg₂ List.append supCol3N6To7S24G2B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G2B0.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 69655158426337910⟩, ⟨false, 69655158426337910⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S24G2B0.highPanels))) = []))))))
    supCol3N6To7S24G2B0_fin

private theorem supCol3N6To7S24G2_ok :
    checkSupportHGroupSpec [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2920734498723639987⟩ supCol3N6To7S24G2 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S24G2_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S24G2B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S24G2B0_ok
  | tail _ hsc =>
    nomatch hsc

private theorem supCol3N6To7S24G3_head :
    checkSupportHGroupHeader ⟨17, 10⟩ supCol3N6To7S24G3 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S24G3B0_bds :
    computeSubcellBounds ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩ ⟨false, 2920734498723639987⟩
      ⟨358823, 400000⟩ ⟨1, 1⟩ supCol3N6To7S24G3B0 =
      some (⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩, ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩, ⟨⟨false, 66782588777331189⟩, ⟨false, 66782588777331189⟩⟩, ⟨⟨false, 277479878071727947⟩, ⟨false, 277479878071727947⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G3B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G3B0.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 66782588777331189⟩, ⟨false, 66782588777331189⟩⟩ ⟨⟨false, 277479878071727947⟩, ⟨false, 277479878071727947⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S24G3B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 27120055427999304⟩, ⟨false, 190003029296653075⟩), (⟨false, 28572882087145309⟩, ⟨false, 181846262261103759⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G3B0_low1 :
    evalSupportLowChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G3B0.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 66782588777331189⟩, ⟨false, 66782588777331189⟩⟩ ⟨⟨false, 277479878071727947⟩, ⟨false, 277479878071727947⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S24G3B0.lowPanels =
      [some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 21828674779785303⟩, ⟨false, 16546269831434847⟩), (⟨false, 19350511074684292⟩, ⟨false, 12560916236395944⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G3B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G3B0.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 66782588777331189⟩, ⟨false, 66782588777331189⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S24G3B0.highPanels =
      [some ⟨⟨37, 100⟩, ⟨835, 1152⟩, [⟨false, 23823716625659782⟩, ⟨false, 16757143836244421⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G3B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G3B0.c
      ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 66782588777331189⟩, ⟨false, 66782588777331189⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S24G3B0.highPanels =
      [some ⟨⟨835, 1152⟩, ⟨1023, 1024⟩, [⟨false, 22937195159856790⟩, ⟨false, 20850050208255992⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S24G3B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨358823, 400000⟩ ⟨1, 1⟩ supCol3N6To7S24G3B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨6637, 25600⟩, [(⟨false, 27120055427999304⟩, ⟨false, 190003029296653075⟩), (⟨false, 28572882087145309⟩, ⟨false, 181846262261103759⟩)]⟩,
      some ⟨⟨6637, 25600⟩, ⟨37, 100⟩, [(⟨false, 21828674779785303⟩, ⟨false, 16546269831434847⟩), (⟨false, 19350511074684292⟩, ⟨false, 12560916236395944⟩)]⟩]
      [some ⟨⟨37, 100⟩, ⟨835, 1152⟩, [⟨false, 23823716625659782⟩, ⟨false, 16757143836244421⟩]⟩,
      some ⟨⟨835, 1152⟩, ⟨1023, 1024⟩, [⟨false, 22937195159856790⟩, ⟨false, 20850050208255992⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S24G3B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2920734498723639987⟩ ⟨358823, 400000⟩ ⟨1, 1⟩ supCol3N6To7S24G3B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S24G3B0_bds supCol3N6To7Sl07_a0_eq supCol3N6To7Sl07_endN_eq supCol3N6To7Sl07_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G3B0.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 66782588777331189⟩, ⟨false, 66782588777331189⟩⟩ ⟨⟨false, 277479878071727947⟩, ⟨false, 277479878071727947⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S24G3B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S24G3B0_low0 (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G3B0.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 66782588777331189⟩, ⟨false, 66782588777331189⟩⟩ ⟨⟨false, 277479878071727947⟩, ⟨false, 277479878071727947⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S24G3B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S24G3B0_low1 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G3B0.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 66782588777331189⟩, ⟨false, 66782588777331189⟩⟩ ⟨⟨false, 277479878071727947⟩, ⟨false, 277479878071727947⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S24G3B0.lowPanels))) = []))))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G3B0.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 66782588777331189⟩, ⟨false, 66782588777331189⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S24G3B0.highPanels)) (congrArg₂ List.append supCol3N6To7S24G3B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G3B0.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 66782588777331189⟩, ⟨false, 66782588777331189⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S24G3B0.highPanels)) (congrArg₂ List.append supCol3N6To7S24G3B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ supCol3N6To7S24G3B0.c ⟨⟨false, 2920734498723639987⟩, ⟨false, 2920734498723639987⟩⟩ ⟨⟨false, 5318061340274314654⟩, ⟨false, 5318061340274314654⟩⟩ ⟨⟨false, 66782588777331189⟩, ⟨false, 66782588777331189⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S24G3B0.highPanels))) = []))))))
    supCol3N6To7S24G3B0_fin

private theorem supCol3N6To7S24G3_ok :
    checkSupportHGroupSpec [6, 7] ⟨8, 5⟩ ⟨17, 10⟩ ⟨18, 5⟩ ⟨4, 5⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2920734498723639987⟩ supCol3N6To7S24G3 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S24G3_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S24G3B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S24G3B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip24_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip24 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip24_head supCol3N6To7Strip24_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S24G0, supCol3N6To7S24G1, supCol3N6To7S24G2, supCol3N6To7S24G3] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S24G0_ok
  | tail _ hgrp =>
    cases hgrp with
    | head => exact supCol3N6To7S24G1_ok
    | tail _ hgrp =>
      cases hgrp with
      | head => exact supCol3N6To7S24G2_ok
      | tail _ hgrp =>
        cases hgrp with
        | head => exact supCol3N6To7S24G3_ok
        | tail _ hgrp =>
          nomatch hgrp

private theorem supCol3N6To7Strip25_dbase :
    computeStripDBaseHi supCol3N6To7Strip25.rhoLo supCol3N6To7Strip25.rhoHi supCol3N6To7Strip25.R
      supCol3N6To7Strip25.bRhoHiHi supCol3N6To7Strip25.bRhoLoHi supCol3N6To7Strip25.sRhoLo = some ⟨false, 2982114906774495727⟩ := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7Strip25_head :
    checkSupportStripHeader [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip25 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S25G0_head :
    checkSupportHGroupHeader ⟨14161, 8000⟩ supCol3N6To7S25G0 = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S25G0B0_bds :
    computeSubcellBounds ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨19, 5⟩ ⟨24477209, 31250000⟩ ⟨false, 2982114906774495727⟩
      ⟨56493, 100000⟩ ⟨1, 1⟩ supCol3N6To7S25G0B0 =
      some (⟨⟨false, 2982114906774495727⟩, ⟨false, 2982114906774495727⟩⟩, ⟨⟨false, 5910379700621362927⟩, ⟨false, 5910379700621362927⟩⟩, ⟨⟨false, 80699046397521768⟩, ⟨false, 80699046397521768⟩⟩, ⟨⟨false, 305024041663880244⟩, ⟨false, 305024041663880244⟩⟩) := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S25G0B0_low0 :
    evalSupportLowChunk16 [6, 7] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨19, 5⟩ supCol3N6To7S25G0B0.c
      ⟨⟨false, 2982114906774495727⟩, ⟨false, 2982114906774495727⟩⟩ ⟨⟨false, 5910379700621362927⟩, ⟨false, 5910379700621362927⟩⟩ ⟨⟨false, 80699046397521768⟩, ⟨false, 80699046397521768⟩⟩ ⟨⟨false, 305024041663880244⟩, ⟨false, 305024041663880244⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S25G0B0.lowPanels =
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 58977650475204851⟩, ⟨false, 212484083869260621⟩), (⟨false, 58601048586317408⟩, ⟨false, 200141111069377335⟩)]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S25G0B0_high0 :
    evalSupportHighChunk16 [6, 7] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨19, 5⟩ supCol3N6To7S25G0B0.c
      ⟨⟨false, 2982114906774495727⟩, ⟨false, 2982114906774495727⟩⟩ ⟨⟨false, 5910379700621362927⟩, ⟨false, 5910379700621362927⟩⟩ ⟨⟨false, 80699046397521768⟩, ⟨false, 80699046397521768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 supCol3N6To7S25G0B0.highPanels =
      [some ⟨⟨19, 50⟩, ⟨3721, 4608⟩, [⟨false, 33387723766893491⟩, ⟨false, 24821996446929493⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S25G0B0_high1 :
    evalSupportHighChunk16 [6, 7] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨19, 5⟩ supCol3N6To7S25G0B0.c
      ⟨⟨false, 2982114906774495727⟩, ⟨false, 2982114906774495727⟩⟩ ⟨⟨false, 5910379700621362927⟩, ⟨false, 5910379700621362927⟩⟩ ⟨⟨false, 80699046397521768⟩, ⟨false, 80699046397521768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 supCol3N6To7S25G0B0.highPanels =
      [some ⟨⟨3721, 4608⟩, ⟨1023, 1024⟩, [⟨false, 14634713163524663⟩, ⟨false, 13773841843643402⟩]⟩] := by
  prawitz_kernel_eq_rfl

private theorem supCol3N6To7S25G0B0_fin :
    checkSupportSubcellHeaderAndFinish [6, 7] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨19, 5⟩ ⟨24477209, 31250000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨56493, 100000⟩ ⟨1, 1⟩ supCol3N6To7S25G0B0 ⟨false, 1127627015668803⟩ ⟨false, 550880233697⟩
      [some ⟨⟨1, 1024⟩, ⟨19, 50⟩, [(⟨false, 58977650475204851⟩, ⟨false, 212484083869260621⟩), (⟨false, 58601048586317408⟩, ⟨false, 200141111069377335⟩)]⟩]
      [some ⟨⟨19, 50⟩, ⟨3721, 4608⟩, [⟨false, 33387723766893491⟩, ⟨false, 24821996446929493⟩]⟩,
      some ⟨⟨3721, 4608⟩, ⟨1023, 1024⟩, [⟨false, 14634713163524663⟩, ⟨false, 13773841843643402⟩]⟩] = true := by
  prawitz_kernel_rfl

private theorem supCol3N6To7S25G0B0_ok :
    checkSupportSubcellSpec [6, 7] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨19, 5⟩ ⟨24477209, 31250000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2982114906774495727⟩ ⟨56493, 100000⟩ ⟨1, 1⟩ supCol3N6To7S25G0B0 = true :=
  checkSupportSubcellSpec_of_chunks supCol3N6To7S25G0B0_bds supCol3N6To7Sl07_a0_eq supCol3N6To7Sl07_endN_eq supCol3N6To7Sl07_endH_eq
    (Eq.trans (evalSupportLowChunks_step [6, 7] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨19, 5⟩ supCol3N6To7S25G0B0.c ⟨⟨false, 2982114906774495727⟩, ⟨false, 2982114906774495727⟩⟩ ⟨⟨false, 5910379700621362927⟩, ⟨false, 5910379700621362927⟩⟩ ⟨⟨false, 80699046397521768⟩, ⟨false, 80699046397521768⟩⟩ ⟨⟨false, 305024041663880244⟩, ⟨false, 305024041663880244⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S25G0B0.lowPanels)) (congrArg₂ List.append supCol3N6To7S25G0B0_low0 ((rfl : pairReduce4 (combPanelSeg addLowVec) (mapLeafOption (supportLowLeaf [6, 7] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨19, 5⟩ supCol3N6To7S25G0B0.c ⟨⟨false, 2982114906774495727⟩, ⟨false, 2982114906774495727⟩⟩ ⟨⟨false, 5910379700621362927⟩, ⟨false, 5910379700621362927⟩⟩ ⟨⟨false, 80699046397521768⟩, ⟨false, 80699046397521768⟩⟩ ⟨⟨false, 305024041663880244⟩, ⟨false, 305024041663880244⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 1 (supCol3N6To7S25G0B0.lowPanels))) = []))))
    (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨19, 5⟩ supCol3N6To7S25G0B0.c ⟨⟨false, 2982114906774495727⟩, ⟨false, 2982114906774495727⟩⟩ ⟨⟨false, 5910379700621362927⟩, ⟨false, 5910379700621362927⟩⟩ ⟨⟨false, 80699046397521768⟩, ⟨false, 80699046397521768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 0 (supCol3N6To7S25G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S25G0B0_high0 (Eq.trans (evalSupportHighChunks_step [6, 7] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨19, 5⟩ supCol3N6To7S25G0B0.c ⟨⟨false, 2982114906774495727⟩, ⟨false, 2982114906774495727⟩⟩ ⟨⟨false, 5910379700621362927⟩, ⟨false, 5910379700621362927⟩⟩ ⟨⟨false, 80699046397521768⟩, ⟨false, 80699046397521768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩ 1 (supCol3N6To7S25G0B0.highPanels)) (congrArg₂ List.append supCol3N6To7S25G0B0_high1 ((rfl : pairReduce4 (combPanelSeg addHighVec) (mapLeafOption (supportHighLeaf [6, 7] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨19, 5⟩ supCol3N6To7S25G0B0.c ⟨⟨false, 2982114906774495727⟩, ⟨false, 2982114906774495727⟩⟩ ⟨⟨false, 5910379700621362927⟩, ⟨false, 5910379700621362927⟩⟩ ⟨⟨false, 80699046397521768⟩, ⟨false, 80699046397521768⟩⟩ ⟨⟨false, 1151217810408641917⟩, ⟨false, 1151217810408641930⟩⟩) (iterDrop16 2 (supCol3N6To7S25G0B0.highPanels))) = []))))))
    supCol3N6To7S25G0B0_fin

private theorem supCol3N6To7S25G0_ok :
    checkSupportHGroupSpec [6, 7] ⟨17, 10⟩ ⟨14161, 8000⟩ ⟨19, 5⟩ ⟨24477209, 31250000⟩
      ⟨1, 1024⟩ ⟨4097, 10000⟩ ⟨false, 2982114906774495727⟩ supCol3N6To7S25G0 = true := by
  refine checkSupportHGroupSpec_of_subcells supCol3N6To7S25G0_head ?_
  intro sc hsc
  change sc ∈ [supCol3N6To7S25G0B0] at hsc
  cases hsc with
  | head => exact supCol3N6To7S25G0B0_ok
  | tail _ hsc =>
    nomatch hsc

theorem supCol3N6To7Strip25_ok :
    checkSupportStripSpec [6, 7] ⟨1, 1024⟩ ⟨4097, 10000⟩ supCol3N6To7Strip25 = true := by
  refine checkSupportStripSpec_of_hGroups supCol3N6To7Strip25_head supCol3N6To7Strip25_dbase ?_
  intro grp hgrp
  change grp ∈ [supCol3N6To7S25G0] at hgrp
  cases hgrp with
  | head => exact supCol3N6To7S25G0_ok
  | tail _ hgrp =>
    nomatch hgrp

end BerryEsseen
