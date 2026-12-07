module

public import BerryEsseen.Certificates.FiniteAcqResourceCerts

/-!
# Chunked Tree & Stage Combinators for `checkFiniteInitChain` and `checkFiniteInitChainWithHCap`

Allows large `FiniteInitTree4` and `FiniteInitChainSpec` certificates to be kernel-checked in small
constant-memory subtree chunks (`≤ 12` leaves per `prawitz_kernel_rfl` lemma), producing the exact
`checkFiniteInitChain ch = true` / `checkFiniteInitChainWithHCap ch hcCapOpt = true` theorem consumed
by `checkSharpPanelCoverDischarged_sound` / `checkSharpPanelCoverDischargedWithHCap_sound`.
-/

@[expose] public section

namespace BerryEsseen.FiniteAcq

theorem checkFiniteInitTreeWithHCap_split {N : Nat} {KI RnegI RposI RmaxI : DInterval}
    {c0Lo capHi : SInt} {rawInOpt : Option DInterval} {dInOpt hcCapSOpt : Option SInt}
    {rawTargetS dTargetS : SInt} {box bL bR : Box4} {axis : Nat} {mid : SRat}
    {left right : FiniteInitTree4}
    (hsp : box.splitAt axis mid = some (bL, bR))
    (hl : checkFiniteInitTreeWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      rawTargetS dTargetS bL left = true)
    (hr : checkFiniteInitTreeWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      rawTargetS dTargetS bR right = true) :
    checkFiniteInitTreeWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      rawTargetS dTargetS box (.split axis mid left right) = true := by
  rw [checkFiniteInitTreeWithHCap, hsp]
  dsimp only
  rw [Bool.and_eq_true]
  exact ⟨hl, hr⟩

theorem checkFiniteInitTree_split {N : Nat} {KI RnegI RposI RmaxI : DInterval}
    {c0Lo capHi : SInt} {rawInOpt : Option DInterval} {dInOpt : Option SInt}
    {rawTargetS dTargetS : SInt} {box bL bR : Box4} {axis : Nat} {mid : SRat}
    {left right : FiniteInitTree4}
    (hsp : box.splitAt axis mid = some (bL, bR))
    (hl : checkFiniteInitTree N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt
      rawTargetS dTargetS bL left = true)
    (hr : checkFiniteInitTree N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt
      rawTargetS dTargetS bR right = true) :
    checkFiniteInitTree N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt
      rawTargetS dTargetS box (.split axis mid left right) = true :=
  checkFiniteInitTreeWithHCap_split hsp hl hr

theorem checkFiniteInitExportTreeWithHCap_split {N : Nat} {KI RnegI RposI RmaxI : DInterval}
    {c0Lo capHi : SInt} {rawInOpt : Option DInterval} {dInOpt hcCapSOpt : Option SInt}
    {rawTargetS dTargetS : SInt} {panelExports : List (Nat × PanelBoxExport)}
    {box bL bR : Box4} {axis : Nat} {mid : SRat} {left right : FiniteInitTree4}
    (hsp : box.splitAt axis mid = some (bL, bR))
    (hl : checkFiniteInitExportTreeWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      rawTargetS dTargetS panelExports bL left = true)
    (hr : checkFiniteInitExportTreeWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      rawTargetS dTargetS panelExports bR right = true) :
    checkFiniteInitExportTreeWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      rawTargetS dTargetS panelExports box (.split axis mid left right) = true := by
  rw [checkFiniteInitExportTreeWithHCap, hsp]
  dsimp only
  rw [Bool.and_eq_true]
  exact ⟨hl, hr⟩

theorem checkFiniteInitExportTree_split {N : Nat} {KI RnegI RposI RmaxI : DInterval}
    {c0Lo capHi : SInt} {rawInOpt : Option DInterval} {dInOpt : Option SInt}
    {rawTargetS dTargetS : SInt} {panelExports : List (Nat × PanelBoxExport)}
    {box bL bR : Box4} {axis : Nat} {mid : SRat} {left right : FiniteInitTree4}
    (hsp : box.splitAt axis mid = some (bL, bR))
    (hl : checkFiniteInitExportTree N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt
      rawTargetS dTargetS panelExports bL left = true)
    (hr : checkFiniteInitExportTree N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt
      rawTargetS dTargetS panelExports bR right = true) :
    checkFiniteInitExportTree N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt
      rawTargetS dTargetS panelExports box (.split axis mid left right) = true :=
  checkFiniteInitExportTreeWithHCap_split hsp hl hr

def stageOkRawIn (rawIn curRaw : Option URat) (N : Nat) : Option (Option DInterval) :=
  match rawIn, curRaw with
  | none, _ => some none
  | some rIn, some rCur =>
    if rIn.valid && rCur.valid && URat.leVal rCur rIn && uratFiveLeTwoN rIn N then
      some (some (DInterval.ofURat rIn))
    else none
  | some _, none => none

def stageOkDIn (dIn curD : Option URat) : Option (Option SInt) :=
  match dIn, curD with
  | none, _ => some none
  | some dIn, some dCur =>
    if dIn.valid && dCur.valid && URat.leVal dCur dIn then
      some (some (DInterval.ofURat dIn).hi)
    else none
  | some _, none => none

def stageNextRaw (curRaw : Option URat) (rawTarget : URat) : Option URat :=
  match curRaw with
  | none => some rawTarget
  | some rC => some (if URat.leVal rC rawTarget then rC else rawTarget)

def stageNextD (curD : Option URat) (dTarget : URat) : Option URat :=
  match curD with
  | none => some dTarget
  | some dC => some (if URat.leVal dC dTarget then dC else dTarget)

theorem checkFiniteInitStageWithHCap_of_tree {N : Nat} {KI RnegI RposI RmaxI : DInterval}
    {c0Lo capHi : SInt} {hcCapSOpt : Option SInt} {root : Box4}
    {curRaw curD nextRaw nextD : Option URat}
    {st : FiniteInitStageSpec} {rawInOpt : Option DInterval} {dInOpt : Option SInt}
    (htgt : (st.rawTarget.valid && st.dTarget.valid && uratFiveLeTwoN st.rawTarget N) = true)
    (hrawIn : stageOkRawIn st.rawIn curRaw N = some rawInOpt)
    (hdIn : stageOkDIn st.dIn curD = some dInOpt)
    (htree : checkFiniteInitTreeWithHCap N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      (DInterval.ofURat st.rawTarget).lo (DInterval.ofURat st.dTarget).lo root st.tree = true)
    (hnextR : stageNextRaw curRaw st.rawTarget = nextRaw)
    (hnextD : stageNextD curD st.dTarget = nextD) :
    checkFiniteInitStageWithHCap N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root curRaw curD st =
      some (nextRaw, nextD) := by
  unfold checkFiniteInitStageWithHCap
  change (if !(st.rawTarget.valid && st.dTarget.valid && uratFiveLeTwoN st.rawTarget N) then none
    else match stageOkRawIn st.rawIn curRaw N, stageOkDIn st.dIn curD with
      | some rOpt, some dOpt =>
        if checkFiniteInitTreeWithHCap N KI RnegI RposI RmaxI c0Lo capHi rOpt dOpt hcCapSOpt
            (DInterval.ofURat st.rawTarget).lo (DInterval.ofURat st.dTarget).lo root st.tree then
          some (stageNextRaw curRaw st.rawTarget, stageNextD curD st.dTarget)
        else none
      | _, _ => none) = some (nextRaw, nextD)
  simp only [htgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrawIn, hdIn, htree, hnextR, hnextD]

theorem checkFiniteInitStage_of_tree {N : Nat} {KI RnegI RposI RmaxI : DInterval}
    {c0Lo capHi : SInt} {root : Box4} {curRaw curD nextRaw nextD : Option URat}
    {st : FiniteInitStageSpec} {rawInOpt : Option DInterval} {dInOpt : Option SInt}
    (htgt : (st.rawTarget.valid && st.dTarget.valid && uratFiveLeTwoN st.rawTarget N) = true)
    (hrawIn : stageOkRawIn st.rawIn curRaw N = some rawInOpt)
    (hdIn : stageOkDIn st.dIn curD = some dInOpt)
    (htree : checkFiniteInitTree N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt
      (DInterval.ofURat st.rawTarget).lo (DInterval.ofURat st.dTarget).lo root st.tree = true)
    (hnextR : stageNextRaw curRaw st.rawTarget = nextRaw)
    (hnextD : stageNextD curD st.dTarget = nextD) :
    checkFiniteInitStage N KI RnegI RposI RmaxI c0Lo capHi root curRaw curD st =
      some (nextRaw, nextD) :=
  checkFiniteInitStageWithHCap_of_tree htgt hrawIn hdIn htree hnextR hnextD

theorem checkFiniteInitStageListWithHCap_nil {N : Nat} {KI RnegI RposI RmaxI : DInterval}
    {c0Lo capHi : SInt} {hcCapSOpt : Option SInt} {root : Box4} {curRaw curD : Option URat} :
    checkFiniteInitStageListWithHCap N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root curRaw curD [] =
      some (curRaw, curD) :=
  rfl

theorem checkFiniteInitStageList_nil {N : Nat} {KI RnegI RposI RmaxI : DInterval}
    {c0Lo capHi : SInt} {root : Box4} {curRaw curD : Option URat} :
    checkFiniteInitStageList N KI RnegI RposI RmaxI c0Lo capHi root curRaw curD [] =
      some (curRaw, curD) :=
  rfl

theorem checkFiniteInitStageListWithHCap_cons {N : Nat} {KI RnegI RposI RmaxI : DInterval}
    {c0Lo capHi : SInt} {hcCapSOpt : Option SInt} {root : Box4}
    {curRaw curD midRaw midD finRaw finD : Option URat}
    {st : FiniteInitStageSpec} {rest : List FiniteInitStageSpec}
    (hst : checkFiniteInitStageWithHCap N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root curRaw curD st =
      some (midRaw, midD))
    (hrest : checkFiniteInitStageListWithHCap N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root midRaw midD rest =
      some (finRaw, finD)) :
    checkFiniteInitStageListWithHCap N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt root curRaw curD (st :: rest) =
      some (finRaw, finD) := by
  simp only [checkFiniteInitStageListWithHCap, hst, hrest]

theorem checkFiniteInitStageList_cons {N : Nat} {KI RnegI RposI RmaxI : DInterval}
    {c0Lo capHi : SInt} {root : Box4} {curRaw curD midRaw midD finRaw finD : Option URat}
    {st : FiniteInitStageSpec} {rest : List FiniteInitStageSpec}
    (hst : checkFiniteInitStage N KI RnegI RposI RmaxI c0Lo capHi root curRaw curD st =
      some (midRaw, midD))
    (hrest : checkFiniteInitStageList N KI RnegI RposI RmaxI c0Lo capHi root midRaw midD rest =
      some (finRaw, finD)) :
    checkFiniteInitStageList N KI RnegI RposI RmaxI c0Lo capHi root curRaw curD (st :: rest) =
      some (finRaw, finD) :=
  checkFiniteInitStageListWithHCap_cons hst hrest

def initChainHeaderOkWithHCap (ch : FiniteInitChainSpec) (hcCapOpt : Option URat) : Bool :=
  (match hcCapOpt with | none => true | some u => u.pos) &&
  Nat.ble 5 ch.N && ch.K.valid && ch.rNeg.pos && ch.rPos.pos && ch.cap.pos &&
  URat.leVal ⟨1, 1⟩ ch.rNeg && URat.leVal ⟨1, 1⟩ ch.rPos &&
  checkMomentRootBox ch.root &&
  ch.panelExports.all (fun (j, e) => Nat.blt j 100 && e.valid)

def initChainHeaderOk (ch : FiniteInitChainSpec) : Bool :=
  initChainHeaderOkWithHCap ch none

theorem checkFiniteInitChainWithHCap_of_parts {ch : FiniteInitChainSpec} {hcCapOpt : Option URat}
    {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt} {hcCapSOpt : Option SInt}
    {curRaw curD : Option URat} {rawInOpt : Option DInterval} {dInOpt : Option SInt}
    (hhdr : initChainHeaderOkWithHCap ch hcCapOpt = true)
    (hKI : KI = DInterval.ofURat ch.K)
    (hRn : RnegI = DInterval.ofURat ch.rNeg)
    (hRp : RposI = DInterval.ofURat ch.rPos)
    (hRm : RmaxI = DInterval.ofURat (if URat.leVal ch.rPos ch.rNeg then ch.rNeg else ch.rPos))
    (hc0 : c0Lo = (DInterval.add (DInterval.ofURat ⟨4097, 10000⟩) (DInterval.divNat KI ch.N)).lo)
    (hcap : capHi = (DInterval.ofURat ch.cap).hi)
    (hhcS : hcCapSOpt = hcCapSOptOf hcCapOpt)
    (hlist : checkFiniteInitStageListWithHCap ch.N KI RnegI RposI RmaxI c0Lo capHi hcCapSOpt ch.root
      none none ch.stages = some (curRaw, curD))
    (hftgt : (ch.finalStage.rawTarget.valid && ch.finalStage.dTarget.valid &&
      uratFiveLeTwoN ch.finalStage.rawTarget ch.N) = true)
    (hfraw : stageOkRawIn ch.finalStage.rawIn curRaw ch.N = some rawInOpt)
    (hfd : stageOkDIn ch.finalStage.dIn curD = some dInOpt)
    (hftree : checkFiniteInitExportTreeWithHCap ch.N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt hcCapSOpt
      (DInterval.ofURat ch.finalStage.rawTarget).lo (DInterval.ofURat ch.finalStage.dTarget).lo
      ch.panelExports ch.root ch.finalStage.tree = true) :
    checkFiniteInitChainWithHCap ch hcCapOpt = true := by
  subst hKI hRn hRp hRm hc0 hcap hhcS
  unfold checkFiniteInitChainWithHCap
  change (initChainHeaderOkWithHCap ch hcCapOpt &&
    match checkFiniteInitStageListWithHCap ch.N _ _ _ _ _ _ _ ch.root none none ch.stages with
    | none => false
    | some (cRaw, cD) =>
      if !(ch.finalStage.rawTarget.valid && ch.finalStage.dTarget.valid &&
           uratFiveLeTwoN ch.finalStage.rawTarget ch.N) then false
      else match stageOkRawIn ch.finalStage.rawIn cRaw ch.N,
                 stageOkDIn ch.finalStage.dIn cD with
        | some rOpt, some dOpt =>
          checkFiniteInitExportTreeWithHCap ch.N _ _ _ _ _ _ rOpt dOpt _
            (DInterval.ofURat ch.finalStage.rawTarget).lo
            (DInterval.ofURat ch.finalStage.dTarget).lo
            ch.panelExports ch.root ch.finalStage.tree
        | _, _ => false) = true
  simp only [hhdr, Bool.true_and, hlist, hftgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hfraw, hfd, hftree]

theorem checkFiniteInitChain_of_parts {ch : FiniteInitChainSpec}
    {KI RnegI RposI RmaxI : DInterval} {c0Lo capHi : SInt}
    {curRaw curD : Option URat} {rawInOpt : Option DInterval} {dInOpt : Option SInt}
    (hhdr : initChainHeaderOk ch = true)
    (hKI : KI = DInterval.ofURat ch.K)
    (hRn : RnegI = DInterval.ofURat ch.rNeg)
    (hRp : RposI = DInterval.ofURat ch.rPos)
    (hRm : RmaxI = DInterval.ofURat (if URat.leVal ch.rPos ch.rNeg then ch.rNeg else ch.rPos))
    (hc0 : c0Lo = (DInterval.add (DInterval.ofURat ⟨4097, 10000⟩) (DInterval.divNat KI ch.N)).lo)
    (hcap : capHi = (DInterval.ofURat ch.cap).hi)
    (hlist : checkFiniteInitStageList ch.N KI RnegI RposI RmaxI c0Lo capHi ch.root
      none none ch.stages = some (curRaw, curD))
    (hftgt : (ch.finalStage.rawTarget.valid && ch.finalStage.dTarget.valid &&
      uratFiveLeTwoN ch.finalStage.rawTarget ch.N) = true)
    (hfraw : stageOkRawIn ch.finalStage.rawIn curRaw ch.N = some rawInOpt)
    (hfd : stageOkDIn ch.finalStage.dIn curD = some dInOpt)
    (hftree : checkFiniteInitExportTree ch.N KI RnegI RposI RmaxI c0Lo capHi rawInOpt dInOpt
      (DInterval.ofURat ch.finalStage.rawTarget).lo (DInterval.ofURat ch.finalStage.dTarget).lo
      ch.panelExports ch.root ch.finalStage.tree = true) :
    checkFiniteInitChain ch = true :=
  checkFiniteInitChainWithHCap_of_parts hhdr hKI hRn hRp hRm hc0 hcap rfl hlist hftgt hfraw hfd hftree

end BerryEsseen.FiniteAcq

end
