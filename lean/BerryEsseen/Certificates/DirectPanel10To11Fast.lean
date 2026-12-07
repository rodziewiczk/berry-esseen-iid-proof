module

public import BerryEsseen.Certificates.DirectPanel10To11Defs

/-!
# Constant-Memory Combinators for `DirectPanel10To11`

Factors `checkDirectPanelEntry1011Discharged` and `checkDirectPanelCover1011Discharged` so that
every `FiniteInitTree4` is verified in small subtree chunks (`≤ 16` leaves per `prawitz_kernel_rfl`
step via `checkRichEmptyTree_split` / `checkRichExportTree_split`), while `runDirectGeom1011` and
`specsCoverRect1011Aux` run once per panel without unfolding `tree`.
-/

@[expose] public section

namespace BerryEsseen.FiniteAcq

/-- Post-tree scalar discharge check for `.panel` entries (never inspects `tree`). -/
def checkDirectPanelPost1011 (tbl : List (Nat × SInt × SInt)) (cfg : DirectBandConfig1011)
    (verifiedSpecs : List FiniteCountSpec) (pL pU : URat) (geomRounds : Nat)
    (exp : DirectPanelExports1011) (rNeg40Opt rPos40Opt : Option Nat)
    (excludeByBinary : Bool) : Bool :=
  match runDirectGeom1011 geomRounds cfg.n tbl cfg.cRay cfg.S cfg.e cfg.q cfg.rFb
      pL pU exp rNeg40Opt rPos40Opt with
  | .fail => false
  | .excluded => true
  | .survived surv =>
    if excludeByBinary then false
    else
      let candSpecs := verifiedSpecs.filter fun sp =>
        !(URat.ltVal sp.pU pL || URat.ltVal pU sp.pL) &&
        checkDirectSurvivorMatchesSpec1011 cfg.n cfg.root.bl cfg.root.bu surv sp
      specsCoverRect1011Aux 6 (uratToRat pL) (uratToRat pU)
        (max (uratToRat cfg.root.rl) (uratToRat surv.rlOut))
        (min (uratToRat cfg.root.ru) (uratToRat surv.ruOut)) candSpecs

theorem checkDirectPanelEntry1011Discharged_of_emptyTree
    {tbl : List (Nat × SInt × SInt)} {cfg : DirectBandConfig1011}
    {verifiedSpecs : List FiniteCountSpec}
    {pL pU : URat} {boxIters : Nat} {tree : FiniteInitTree4}
    {muPanelCap hcHi pL_lo pU_hi c0Lo capHi : SInt} {KI RfbI : DInterval}
    (hdr : (pL.pos && pU.pos && URat.ltVal pL pU && URat.ltVal pU ⟨1, 1⟩) = true)
    (hmu : panelMuCapSInt pL pU = some muPanelCap)
    (hhc : hcHi = (DInterval.ofURat cfg.hcap).hi)
    (hKI : KI = DInterval.ofURat cfg.K)
    (hRfb : RfbI = DInterval.ofURat cfg.rFb)
    (hpL : pL_lo = (DInterval.ofURat pL).lo)
    (hpU : pU_hi = (DInterval.ofURat pU).hi)
    (hc0 : c0Lo = (DInterval.add (DInterval.ofURat ⟨4097, 10000⟩) (DInterval.divNat KI cfg.n)).lo)
    (hcap : capHi = (DInterval.ofURat cfg.cap).hi)
    (htree : checkRichEmptyTree boxIters cfg.n hcHi KI RfbI cfg.negRays cfg.posRays
      pL_lo pU_hi muPanelCap c0Lo capHi cfg.root tree = true) :
    checkDirectPanelEntry1011Discharged tbl cfg verifiedSpecs
      ⟨pL, pU, .emptyTree boxIters tree⟩ = true := by
  subst hhc hKI hRfb hpL hpU hc0 hcap
  unfold checkDirectPanelEntry1011Discharged evalDirectPanelEntry1011
  simp only [hdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmu, htree]

theorem checkDirectPanelEntry1011Discharged_of_panel
    {tbl : List (Nat × SInt × SInt)} {cfg : DirectBandConfig1011}
    {verifiedSpecs : List FiniteCountSpec}
    {pL pU : URat} {boxIters geomRounds : Nat} {exp : DirectPanelExports1011}
    {rNeg40Opt rPos40Opt : Option Nat} {excludeByBinary : Bool} {tree : FiniteInitTree4}
    {muPanelCap hcHi pL_lo pU_hi c0Lo capHi : SInt} {KI RfbI : DInterval}
    (hdr : (pL.pos && pU.pos && URat.ltVal pL pU && URat.ltVal pU ⟨1, 1⟩) = true)
    (hexp : exp.valid = true)
    (hmu : panelMuCapSInt pL pU = some muPanelCap)
    (hhc : hcHi = (DInterval.ofURat cfg.hcap).hi)
    (hKI : KI = DInterval.ofURat cfg.K)
    (hRfb : RfbI = DInterval.ofURat cfg.rFb)
    (hpL : pL_lo = (DInterval.ofURat pL).lo)
    (hpU : pU_hi = (DInterval.ofURat pU).hi)
    (hc0 : c0Lo = (DInterval.add (DInterval.ofURat ⟨4097, 10000⟩) (DInterval.divNat KI cfg.n)).lo)
    (hcap : capHi = (DInterval.ofURat cfg.cap).hi)
    (htree : checkRichExportTree boxIters cfg.n hcHi KI RfbI cfg.negRays cfg.posRays
      pL_lo pU_hi muPanelCap c0Lo capHi exp cfg.root tree = true)
    (hpost : checkDirectPanelPost1011 tbl cfg verifiedSpecs pL pU geomRounds exp
      rNeg40Opt rPos40Opt excludeByBinary = true) :
    checkDirectPanelEntry1011Discharged tbl cfg verifiedSpecs
      ⟨pL, pU, .panel boxIters geomRounds exp rNeg40Opt rPos40Opt excludeByBinary tree⟩ = true := by
  subst hhc hKI hRfb hpL hpU hc0 hcap
  unfold checkDirectPanelEntry1011Discharged evalDirectPanelEntry1011
  simp only [hdr, hexp, htree, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmu]
  unfold checkDirectPanelPost1011 at hpost
  cases hg : runDirectGeom1011 geomRounds cfg.n tbl cfg.cRay cfg.S cfg.e cfg.q cfg.rFb
      pL pU exp rNeg40Opt rPos40Opt with
  | fail => simp only [hg] at hpost; cases hpost
  | excluded => rfl
  | survived surv =>
    simp only [hg] at hpost
    cases excludeByBinary with
    | true => simp at hpost
    | false => exact hpost

theorem directPanelAllDischarged_nil {tbl : List (Nat × SInt × SInt)} {cfg : DirectBandConfig1011}
    {verifiedSpecs : List FiniteCountSpec} :
    ([].all (checkDirectPanelEntry1011Discharged tbl cfg verifiedSpecs)) = true :=
  rfl

theorem directPanelAllDischarged_cons {tbl : List (Nat × SInt × SInt)} {cfg : DirectBandConfig1011}
    {verifiedSpecs : List FiniteCountSpec}
    {en : DirectPanelEntry1011} {rest : List DirectPanelEntry1011}
    (hen : checkDirectPanelEntry1011Discharged tbl cfg verifiedSpecs en = true)
    (hrest : (rest.all (checkDirectPanelEntry1011Discharged tbl cfg verifiedSpecs)) = true) :
    ((en :: rest).all (checkDirectPanelEntry1011Discharged tbl cfg verifiedSpecs)) = true := by
  simp only [List.all_cons, hen, hrest, Bool.and_self]

/-- Shallow cover header check (never evaluates panel trees or scalar geometry). -/
def checkDirectCoverEndpoints1011 (pStart pEnd : URat)
    (entries : List DirectPanelEntry1011) : Bool :=
  pStart.pos && pEnd.pos && URat.leVal pStart pEnd &&
  match entries with
  | [] => false
  | first :: rest =>
    URat.leVal first.pL pStart &&
    directEntriesCoverAux first.pU pEnd rest

theorem checkDirectPanelCover1011Discharged_of_parts
    {tbl : List (Nat × SInt × SInt)} {cfg : DirectBandConfig1011}
    {pStart pEnd : URat} {entries : List DirectPanelEntry1011}
    {verifiedSpecs : List FiniteCountSpec}
    (hcfg : checkDirectBandConfig1011 tbl cfg = true)
    (hend : checkDirectCoverEndpoints1011 pStart pEnd entries = true)
    (hall : (entries.all (checkDirectPanelEntry1011Discharged tbl cfg verifiedSpecs)) = true) :
    checkDirectPanelCover1011Discharged tbl cfg pStart pEnd entries verifiedSpecs = true := by
  unfold checkDirectPanelCover1011Discharged
  unfold checkDirectCoverEndpoints1011 at hend
  simp only [Bool.and_eq_true] at hend ⊢
  rcases hend with ⟨⟨⟨hpS, hpE⟩, hSE⟩, hbody⟩
  refine ⟨⟨⟨⟨hcfg, hpS⟩, hpE⟩, hSE⟩, ?_⟩
  cases entries with
  | nil => cases hbody
  | cons first rest =>
    simp only [Bool.and_eq_true] at hbody ⊢
    exact ⟨hbody, hall⟩

end BerryEsseen.FiniteAcq

end
