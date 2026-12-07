module

public import BerryEsseen.Certificates.Data.FiveToNineUnivBins

/-!
# Pure Kernel-Executable High-Frequency & Low-Frequency Tables for `n = 5..9` (`j:finite:numerical539`)

Defines the pure `Bool` / `Nat` / `URat` / `SInt` / `DInterval` constant tables and strictly
forced 512-bin high-frequency evaluator (`checkHighStripRow4`) over `univHighBins512`.
Real soundness theorems are proved in `BerryEsseen.Certificates.FiveToNineHighCerts`, and
`prawitz_kernel_rfl` row certificates are proved in
`BerryEsseen.Certificates.Data.FiveToNineHighRowChecks`.
-/

@[expose] public section

namespace BerryEsseen

/-- Tight rational lower bound on `√n` (`n = 5..9`, denominator `10^10` or `1`). -/
def fiveToNineSqrtLo : Nat → URat
  | 5 => ⟨22360679774, 10000000000⟩
  | 6 => ⟨24494897427, 10000000000⟩
  | 7 => ⟨26457513110, 10000000000⟩
  | 8 => ⟨28284271247, 10000000000⟩
  | 9 => ⟨3, 1⟩
  | _ => ⟨1, 1⟩

/-- Tight rational upper bound on `√n` (`n = 5..9`, denominator `10^10` or `1`). -/
def fiveToNineSqrtHi : Nat → URat
  | 5 => ⟨22360679775, 10000000000⟩
  | 6 => ⟨24494897428, 10000000000⟩
  | 7 => ⟨26457513111, 10000000000⟩
  | 8 => ⟨28284271248, 10000000000⟩
  | 9 => ⟨3, 1⟩
  | _ => ⟨4, 1⟩

/-- Six certified `lowGaussianMoment` rational upper bounds for a fixed index `n`. -/
structure FiveToNineLGMSpec where
  lg2_nm1 : URat
  lg4_nm1 : URat
  lg6_n : URat
  lg4_n : URat
  lg3_nm1 : URat
  lg5_min : URat
deriving Repr, DecidableEq

/-- Precomputed `K = 6` rational upper bounds (`den = 10^12`) on `lowGaussianMoment` for `n = 5..9`. -/
def fiveToNineLGMCaps : Nat → FiveToNineLGMSpec
  | 5 =>
    ⟨⟨31136716523, 1000000000000⟩, ⟨4398454276, 1000000000000⟩, ⟨690777402, 1000000000000⟩,
     ⟨4036161330, 1000000000000⟩, ⟨11275501304, 1000000000000⟩, ⟨2046140151, 1000000000000⟩⟩
  | 6 =>
    ⟨⟨29029495072, 1000000000000⟩, ⟨4036161330, 1000000000000⟩, ⟨628576306, 1000000000000⟩,
     ⟨3706582521, 1000000000000⟩, ⟨10416014293, 1000000000000⟩, ⟨1889821087, 1000000000000⟩⟩
  | 7 =>
    ⟨⟨27095104740, 1000000000000⟩, ⟨3706582521, 1000000000000⟩, ⟨572293810, 1000000000000⟩,
     ⟨3406598957, 1000000000000⟩, ⟨9631029595, 1000000000000⟩, ⟨1746264158, 1000000000000⟩⟩
  | 8 =>
    ⟨⟨25317981720, 1000000000000⟩, ⟨3406598957, 1000000000000⟩, ⟨521345897, 1000000000000⟩,
     ⟨3133399943, 1000000000000⟩, ⟨8913620944, 1000000000000⟩, ⟨1614382868, 1000000000000⟩⟩
  | _ =>
    ⟨⟨23684043229, 1000000000000⟩, ⟨3133399943, 1000000000000⟩, ⟨475207677, 1000000000000⟩,
     ⟨2884451740, 1000000000000⟩, ⟨8257534928, 1000000000000⟩, ⟨1493185929, 1000000000000⟩⟩

/-- Certified strip row `[rl, ru]` with support radius `R` and four `G_skew`-bucketed
`fourierHighIntegral P n` upper bounds:
- `cap0` (`G_skew = 10`, general `|γ| ≤ ru`),
- `cap1` (`G_skew = 961 / 2500`, `|γ| ≤ 31 / 50 = 0.62`),
- `cap2` (`G_skew = 196 / 625`, `|γ| ≤ 14 / 25 = 0.56`),
- `cap3` (`G_skew = 81 / 400`, `|γ| ≤ 9 / 20 = 0.45`). -/
structure HighStripRowSpec where
  n : Nat
  rl : URat
  ru : URat
  R : URat
  cap0 : URat
  cap1 : URat
  cap2 : URat
  cap3 : URat
deriving Repr, DecidableEq

/-- Strict C++ kernel `Nat` evaluator collapsing arbitrary `Nat` ASTs to `LitVal::Nat`. -/
def forceHighNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (Nat.succ k)

@[simp] theorem forceHighNat_eq {α : Type} (n : Nat) (f : Nat → α) :
    forceHighNat n f = f n := by
  cases n <;> rfl

/-- Strict C++ kernel `Bool` evaluator discarding thunk DAGs. -/
def forceHighBool {α : Type} (b : Bool) (f : Bool → α) : α :=
  cond b (f true) (f false)

@[simp] theorem forceHighBool_eq {α : Type} (b : Bool) (f : Bool → α) :
    forceHighBool b f = f b := by
  cases b <;> rfl

/-- Strict C++ kernel `SInt` evaluator collapsing to a flat `⟨Bool, LitVal::Nat⟩` constructor. -/
def forceHighSInt {α : Type} (s : SInt) (f : SInt → α) : α :=
  forceHighBool s.neg fun ng =>
    forceHighNat s.mag fun mg =>
      f ⟨ng, mg⟩

@[simp] theorem forceHighSInt_eq {α : Type} (s : SInt) (f : SInt → α) :
    forceHighSInt s f = f s := by
  rcases s with ⟨ng, mg⟩
  simp [forceHighSInt]

/-- Strict C++ kernel `DInterval` evaluator collapsing both endpoints to flat literals. -/
def forceHighDI {α : Type} (d : DInterval) (f : DInterval → α) : α :=
  forceHighSInt d.lo fun lo =>
    forceHighSInt d.hi fun hi =>
      f ⟨lo, hi⟩

@[simp] theorem forceHighDI_eq {α : Type} (d : DInterval) (f : DInterval → α) :
    forceHighDI d f = f d := by
  rcases d with ⟨lo, hi⟩
  simp [forceHighDI]

/-- Checked lower bound `qLo` (`0 ≤ qLo.toReal ≤ fourierProfileQ z`) for all `0 ≤ z ≤ zHi.toReal`
given `0 ≤ zHi.toReal` and `a0I` enclosing `fourierProfileA0`. -/
def profileQLoChecked (a0I : DInterval) (zHi : SInt) : Option SInt :=
  let zPt : DInterval := ⟨zHi, zHi⟩
  cond (SInt.ble zHi (DInterval.ofNat 4).lo)
    (let val := DInterval.sub (DInterval.ofURat ⟨1, 2⟩)
        (DInterval.mul (DInterval.ofURat ⟨62, 625⟩) zPt)
     some (SInt.maxZero val.lo))
    (cond (SInt.ble zHi DInterval.twoPiLoVal)
      (Option.bind (DInterval.sinCosChecked zPt) fun sc =>
        let den := DInterval.sq zPt
        cond den.posGuard
          (let num := DInterval.mul a0I (DInterval.sub (DInterval.ofNat 1) sc.2)
           some (SInt.maxZero (DInterval.divPos num den).lo))
          none)
      (some SInt.zero))

/-- Precomputed strip-level `DInterval` bounds (`r - 1`, `M_4`, `M_5`, `D`, `G_mod`). -/
structure StripParamsDI where
  rSub1I : DInterval
  m4Hi : SInt
  m5Hi : SInt
  dHi : SInt
  gModHi : SInt
deriving Repr, DecidableEq

def forceHighStripParams {α : Type} (sp : StripParamsDI) (f : StripParamsDI → α) : α :=
  forceHighDI sp.rSub1I fun rSub1I =>
  forceHighSInt sp.m4Hi fun m4Hi =>
  forceHighSInt sp.m5Hi fun m5Hi =>
  forceHighSInt sp.dHi fun dHi =>
  forceHighSInt sp.gModHi fun gModHi =>
    f ⟨rSub1I, m4Hi, m5Hi, dHi, gModHi⟩

@[simp] theorem forceHighStripParams_eq {α : Type} (sp : StripParamsDI) (f : StripParamsDI → α) :
    forceHighStripParams sp f = f sp := by
  rcases sp with ⟨_, _, _, _, _⟩
  simp [forceHighStripParams]

/-- Computes outward strip parameters on `[rl, ru]` with support cap `R`, checking `1 ≤ rl ≤ ru`,
`0 < R`, and `R ≤ √(rl^2 + 8)`. -/
def computeStripParamsChecked (rl ru R : URat) : Option StripParamsDI :=
  cond (rl.valid && ru.valid && R.pos && URat.leVal ⟨1, 1⟩ rl && URat.leVal rl ru)
    (let lI := DInterval.ofURat rl
     let rI := DInterval.ofURat ru
     let rRadI := DInterval.ofURat R
     let rSub1I := DInterval.ofURat ⟨Nat.sub ru.num ru.den, ru.den⟩
     let rPlusHalf := DInterval.add rRadI (DInterval.ofURat ⟨1, 2⟩)
     cond rPlusHalf.posGuard
       (let m4a := (DInterval.mul rRadI rI).hi
        let m4b := (DInterval.add (DInterval.ofNat 1)
          (DInterval.mul
            (DInterval.divPos (DInterval.sq (DInterval.add rRadI (DInterval.ofNat 1))) rPlusHalf)
            rSub1I)).hi
        let m4Hi := SInt.maxZero (SInt.min m4a m4b)
        let r2 := DInterval.sq rRadI
        let r3 := DInterval.mul r2 rRadI
        let polyR := DInterval.add
          (DInterval.add r3 (DInterval.mulNat 2 r2))
          (DInterval.add (DInterval.mulNat 3 rRadI) (DInterval.ofURat ⟨3, 2⟩))
        let m5a := (DInterval.mul rRadI ⟨SInt.zero, m4Hi⟩).hi
        let m5b := (DInterval.add (DInterval.ofNat 1)
          (DInterval.mul (DInterval.divPos polyR rPlusHalf) rSub1I)).hi
        let m5Hi := SInt.maxZero (SInt.min m5a m5b)
        Option.bind (DInterval.sqrtChecked (DInterval.add (DInterval.sq rI) (DInterval.ofNat 8))) fun sqR8 =>
          Option.bind (DInterval.sqrtChecked (DInterval.add (DInterval.sq lI) (DInterval.ofNat 8))) fun sqL8 =>
            cond (SInt.ble rRadI.hi sqL8.lo)
              (let zLo := SInt.maxZero (DInterval.divNat (DInterval.sub sqR8 rI) 2).lo
               let surBLHi := (DInterval.divNat (DInterval.sub sqL8 lI) 2).hi
               let dHi := (DInterval.add rI ⟨SInt.zero, SInt.min (DInterval.ofNat 1).hi surBLHi⟩).hi
               let gma := (DInterval.mul rSub1I (DInterval.add rI (DInterval.ofURat ⟨5, 3⟩))).hi
               let gmb := (DInterval.sub (DInterval.sq rI) (DInterval.sq ⟨zLo, zLo⟩)).hi
               let gModHi := SInt.maxZero (SInt.min gma gmb)
               some ⟨rSub1I, m4Hi, m5Hi, dHi, gModHi⟩)
              none)
       none)
    none

/-- Shared per-bin `DInterval` bounds independent of the `G_skew` bucket. -/
structure BinSharedDI where
  auHi : SInt
  muHi : SInt
  buBaseHi : SInt
  u1CubeHi : SInt
  oneSubGu1Hi : SInt
  gHi : SInt
  gPowNHi : SInt
  muPowNHi : SInt
  wtHi : SInt
deriving Repr, DecidableEq

def forceHighBinShared {α : Type} (sh : BinSharedDI) (f : BinSharedDI → α) : α :=
  forceHighSInt sh.auHi fun auHi =>
  forceHighSInt sh.muHi fun muHi =>
  forceHighSInt sh.buBaseHi fun buBaseHi =>
  forceHighSInt sh.u1CubeHi fun u1CubeHi =>
  forceHighSInt sh.oneSubGu1Hi fun oneSubGu1Hi =>
  forceHighSInt sh.gHi fun gHi =>
  forceHighSInt sh.gPowNHi fun gPowNHi =>
  forceHighSInt sh.muPowNHi fun muPowNHi =>
  forceHighSInt sh.wtHi fun wtHi =>
    f ⟨auHi, muHi, buBaseHi, u1CubeHi, oneSubGu1Hi, gHi, gPowNHi, muPowNHi, wtHi⟩

@[simp] theorem forceHighBinShared_eq {α : Type} (sh : BinSharedDI) (f : BinSharedDI → α) :
    forceHighBinShared sh f = f sh := by
  rcases sh with ⟨_, _, _, _, _, _, _, _, _⟩
  simp [forceHighBinShared]

def forceHighQuadSInt {α : Type} (q : SInt × SInt × SInt × SInt)
    (f : (SInt × SInt × SInt × SInt) → α) : α :=
  forceHighSInt q.1 fun c0 =>
  forceHighSInt q.2.1 fun c1 =>
  forceHighSInt q.2.2.1 fun c2 =>
  forceHighSInt q.2.2.2 fun c3 =>
    f (c0, c1, c2, c3)

@[simp] theorem forceHighQuadSInt_eq {α : Type} (q : SInt × SInt × SInt × SInt)
    (f : (SInt × SInt × SInt × SInt) → α) :
    forceHighQuadSInt q f = f q := by
  rcases q with ⟨c0, c1, c2, c3⟩
  simp [forceHighQuadSInt]

/-- Evaluates the strip-dependent shared bounds from pre-evaluated `ub : UnivBinDI`,
strictly forcing `zHi`, `qLo`, and radicands before `profileQLoChecked` and `sqrtChecked`. -/
def evalBinSharedWithUniv (a0I : DInterval) (sp : StripParamsDI) (n : Nat)
    (ub : UnivBinDI) : Option BinSharedDI :=
  let radI := DInterval.ofURat ⟨21, 8192⟩
  let d1I := DInterval.add ub.d0I (DInterval.divNat (DInterval.mul sp.rSub1I ub.uISq) 2)
  let f1Mid := DInterval.add ub.cmSubGmI
    (DInterval.divNat (DInterval.mul sp.rSub1I ub.um3) 6)
  let au1Hi := SInt.add (DInterval.absHi f1Mid)
    (DInterval.mul ⟨SInt.zero, DInterval.absHi d1I⟩ radI).hi
  let auHi := SInt.max ub.au0Hi au1Hi
  forceHighSInt (SInt.maxZero (DInterval.mul ⟨SInt.zero, sp.dHi⟩ ub.u1I).hi) fun zHi =>
  Option.bind (profileQLoChecked a0I zHi) fun qLoRaw =>
  forceHighSInt qLoRaw fun qLo =>
  forceHighSInt (SInt.maxZero
    (DInterval.sub (DInterval.ofNat 1)
      (DInterval.mulNat 2 (DInterval.mul ub.u0Sq ⟨qLo, qLo⟩))).hi) fun radProfHi =>
  Option.bind (DInterval.sqrtChecked ⟨SInt.zero, radProfHi⟩) fun mProfI =>
    let cAdd := DInterval.add ub.cI (DInterval.divNat (DInterval.mul sp.rSub1I ub.uI3) 6)
    let reSqHi := SInt.max (DInterval.sq ub.cI).hi (DInterval.sq cAdd).hi
    let imSqHi := (DInterval.mul (DInterval.divNat ub.u1Pow6 36) ⟨SInt.zero, sp.gModHi⟩).hi
    forceHighSInt (SInt.add reSqHi imSqHi) fun sumSqHi =>
    Option.bind (DInterval.sqrtChecked ⟨SInt.zero, sumSqHi⟩) fun mCoordI =>
      forceHighSInt (SInt.min (DInterval.ofNat 1).hi (SInt.min mProfI.hi mCoordI.hi)) fun muHi =>
      let buBaseHi := SInt.maxZero (SInt.min
        (DInterval.divNat (DInterval.mul ⟨SInt.zero, sp.m4Hi⟩ ub.u1Pow4) 24).hi
        (DInterval.divNat (DInterval.mul ⟨SInt.zero, sp.m5Hi⟩ ub.u1Pow5) 120).hi)
      let gPowNHi := (DInterval.pow ⟨SInt.zero, ub.gHi⟩ n).hi
      let muPowNHi := (DInterval.pow ⟨SInt.zero, muHi⟩ n).hi
      forceHighBinShared
        ⟨auHi, muHi, buBaseHi, ub.u1CubeHi, ub.oneSubGu1Hi, ub.gHi, gPowNHi, muPowNHi, ub.wtHi⟩
        fun sh => some sh

/-- Evaluates the shared `G_skew`-independent bounds on bin `k` (`k < 512`) covering
`[(2048 + 21 * k) / 4096, (2048 + 21 * (k + 1)) / 4096]`. -/
def evalBinShared (a0I : DInterval) (sp : StripParamsDI) (n k : Nat) : Option BinSharedDI :=
  Option.bind (evalUnivBin k) (evalBinSharedWithUniv a0I sp n)

/-- Structural sum `∑_{j=0}^{k-1} mu^j * W^{n - 1 - j}` upper bound. -/
def geomSumUpperAux (muPt wPt : DInterval) (n : Nat) : Nat → SInt
  | 0 => SInt.zero
  | j + 1 =>
    SInt.add (geomSumUpperAux muPt wPt n j)
      (DInterval.mul (DInterval.pow muPt j) (DInterval.pow wPt (Nat.sub (Nat.sub n 1) j))).hi

/-- Evaluates `(cap_k * wt_k)` upper bound for a single `sG` (`√G ≤ sG.toReal`),
strictly forcing radicands and `onePlusBu2SqrtI.hi` before `sqrtChecked` and `geomSumUpperAux`. -/
def evalBinForSqrtG (n : Nat) (sh : BinSharedDI) (sG : SInt) : Option SInt :=
  forceHighSInt (DInterval.divNat (DInterval.mul ⟨SInt.zero, sG⟩ ⟨SInt.zero, sh.u1CubeHi⟩) 6).hi fun buHi =>
  forceHighSInt (SInt.add sh.buBaseHi
    (DInterval.mul ⟨SInt.zero, buHi⟩ ⟨SInt.zero, sh.oneSubGu1Hi⟩).hi) fun capBHi =>
  forceHighSInt (SInt.add (DInterval.sq ⟨SInt.zero, sh.auHi⟩).hi
    (DInterval.sq ⟨SInt.zero, capBHi⟩).hi) fun abSqHi =>
  Option.bind (DInterval.sqrtChecked ⟨SInt.zero, abSqHi⟩) fun abNormI =>
  forceHighSInt abNormI.hi fun abNormHi =>
  forceHighSInt (DInterval.sq ⟨SInt.zero, buHi⟩).hi fun buSqHi =>
  Option.bind (DInterval.sqrtChecked
      (DInterval.add (DInterval.ofNat 1) ⟨SInt.zero, buSqHi⟩)) fun onePlusBu2SqrtI =>
  forceHighSInt onePlusBu2SqrtI.hi fun opbuHi =>
  forceHighSInt (DInterval.mul ⟨SInt.zero, sh.gHi⟩ ⟨SInt.zero, opbuHi⟩).hi fun wHi =>
  forceHighSInt (geomSumUpperAux ⟨SInt.zero, sh.muHi⟩ ⟨SInt.zero, wHi⟩ n n) fun geomHi =>
  forceHighSInt (DInterval.pow ⟨SInt.zero, opbuHi⟩ (Nat.sub n 2)).hi fun rpowHi =>
    let ch2 := Nat.div (Nat.mul n (Nat.sub n 1)) 2
    let part2Hi := (DInterval.mul (DInterval.mulNat ch2 ⟨SInt.zero, buSqHi⟩)
      (DInterval.mul ⟨SInt.zero, sh.gPowNHi⟩ ⟨SInt.zero, rpowHi⟩)).hi
    let t1Hi := SInt.add
      (DInterval.mul ⟨SInt.zero, abNormHi⟩ ⟨SInt.zero, geomHi⟩).hi part2Hi
    Option.bind (DInterval.sqrtChecked
        (DInterval.add (DInterval.ofNat 1)
          (DInterval.mulNat (Nat.mul n n) ⟨SInt.zero, buSqHi⟩))) fun edgeSqrtI =>
      forceHighSInt edgeSqrtI.hi fun edgeHi =>
      let t2Hi := SInt.add sh.muPowNHi
        (DInterval.mul ⟨SInt.zero, sh.gPowNHi⟩ ⟨SInt.zero, edgeHi⟩).hi
      let capK := SInt.min t1Hi t2Hi
      forceHighSInt (DInterval.mul ⟨SInt.zero, capK⟩ ⟨SInt.zero, sh.wtHi⟩).hi fun out =>
        some out

/-- Evaluates all 4 `G_skew` bucket contributions on a pre-evaluated `ub : UnivBinDI`. -/
def evalBinQuadWithUniv (a0I : DInterval) (sp : StripParamsDI) (n : Nat)
    (sG0 sG1 sG2 sG3 : SInt) (ub : UnivBinDI) : Option (SInt × SInt × SInt × SInt) :=
  Option.bind (evalBinSharedWithUniv a0I sp n ub) fun sh =>
  Option.bind (evalBinForSqrtG n sh sG0) fun c0 =>
  Option.bind (evalBinForSqrtG n sh sG1) fun c1 =>
  Option.bind (evalBinForSqrtG n sh sG2) fun c2 =>
  Option.bind (evalBinForSqrtG n sh sG3) fun c3 =>
    forceHighQuadSInt (c0, c1, c2, c3) fun q => some q

/-- Evaluates all 4 `G_skew` bucket contributions on bin `k`, sharing `evalBinShared`. -/
def evalBinQuad (a0I : DInterval) (sp : StripParamsDI) (n : Nat)
    (sG0 sG1 sG2 sG3 : SInt) (k : Nat) : Option (SInt × SInt × SInt × SInt) :=
  Option.bind (evalBinShared a0I sp n k) fun sh =>
  Option.bind (evalBinForSqrtG n sh sG0) fun c0 =>
  Option.bind (evalBinForSqrtG n sh sG1) fun c1 =>
  Option.bind (evalBinForSqrtG n sh sG2) fun c2 =>
  Option.bind (evalBinForSqrtG n sh sG3) fun c3 =>
    some (c0, c1, c2, c3)

/-- Componentwise `SInt.add` on 4-tuples. -/
@[inline] def addQuadSInt (a b : SInt × SInt × SInt × SInt) : SInt × SInt × SInt × SInt :=
  (SInt.add a.1 b.1, SInt.add a.2.1 b.2.1, SInt.add a.2.2.1 b.2.2.1, SInt.add a.2.2.2 b.2.2.2)

/-- Balanced binary-tree accumulator consuming `len` elements from a concrete `List UnivBinDI`
in `O(len)` total cons steps, strictly forcing every sum node to flat `LitVal` constructors. -/
def evalHighBinsSlice (f : UnivBinDI → Option (SInt × SInt × SInt × SInt)) :
    Nat → Nat → List UnivBinDI → Option ((SInt × SInt × SInt × SInt) × List UnivBinDI)
  | 0, _, _ => none
  | _ + 1, 0, ubs => some ((SInt.zero, SInt.zero, SInt.zero, SInt.zero), ubs)
  | _ + 1, 1, ubs =>
    match ubs with
    | ub :: rest => Option.bind (f ub) fun q => some (q, rest)
    | [] => none
  | fuel + 1, len, ubs =>
    let half := Nat.div len 2
    Option.bind (evalHighBinsSlice f fuel half ubs) fun lr =>
    Option.bind (evalHighBinsSlice f fuel (Nat.sub len half) lr.2) fun rr =>
      forceHighQuadSInt (addQuadSInt lr.1 rr.1) fun s => some (s, rr.2)

/-- Balanced binary-tree accumulator over `[lo, lo + len)` (depth `10` for `len = 512`). -/
def evalHighBinsTree (f : Nat → Option (SInt × SInt × SInt × SInt)) :
    Nat → Nat → Nat → Option (SInt × SInt × SInt × SInt)
  | 0, _, _ => none
  | _ + 1, _, 0 => some (SInt.zero, SInt.zero, SInt.zero, SInt.zero)
  | _ + 1, lo, 1 => f lo
  | fuel + 1, lo, len =>
    let half := Nat.div len 2
    Option.bind (evalHighBinsTree f fuel lo half) fun left =>
    Option.bind (evalHighBinsTree f fuel (Nat.add lo half) (Nat.sub len half)) fun right =>
      some (addQuadSInt left right)

/-- Checked outward upper bound on `compensatedTailBound n (25 / 8) G` given `√G ≤ sG.toReal`. -/
def evalTailForSqrtG (n : Nat) (sG : SInt) : Option SInt :=
  let tI := DInterval.ofURat ⟨25, 8⟩
  let invTI := DInterval.ofURat ⟨8, 25⟩
  let denom := DInterval.mulNat n tI
  cond denom.posGuard
    (Option.bind (DInterval.expNegEightChecked (DInterval.divNat (DInterval.sq tI) 2)) fun eT =>
      let tailPart1 := (DInterval.divNat (DInterval.sq invTI) 2).hi
      let eNTHi := (DInterval.pow eT n).hi
      let fac1Hi := (DInterval.divPos ⟨SInt.zero, eNTHi⟩ denom).hi
      let fac2Hi := SInt.add (DInterval.pow invTI 3).hi
        (DInterval.divNat (DInterval.mulNat n ⟨SInt.zero, sG⟩) 6).hi
      some (SInt.add tailPart1 (DInterval.mul ⟨SInt.zero, fac1Hi⟩ ⟨SInt.zero, fac2Hi⟩).hi))
    none

/-- Helper computing `⌈√(min G_mod gCap)⌉` on the `2^60` grid. -/
def computeBucketSqrtG (gModHi : SInt) (gCap : URat) : Option SInt :=
  forceHighSInt (SInt.min gModHi (DInterval.ofURat gCap).hi) fun gHi =>
    Option.bind (DInterval.sqrtChecked ⟨SInt.zero, gHi⟩) fun sqI =>
      forceHighSInt sqI.hi fun out => some out

def checkHighRowTailAndCaps (spec : HighStripRowSpec)
    (sG0 sG1 sG2 sG3 : SInt) (midSum : SInt × SInt × SInt × SInt) : Bool :=
  match evalTailForSqrtG spec.n sG0,
        evalTailForSqrtG spec.n sG1,
        evalTailForSqrtG spec.n sG2,
        evalTailForSqrtG spec.n sG3 with
  | some t0, some t1, some t2, some t3 =>
    SInt.ble (SInt.add midSum.1 t0) (DInterval.ofURat spec.cap0).lo &&
    SInt.ble (SInt.add midSum.2.1 t1) (DInterval.ofURat spec.cap1).lo &&
    SInt.ble (SInt.add midSum.2.2.1 t2) (DInterval.ofURat spec.cap2).lo &&
    SInt.ble (SInt.add midSum.2.2.2 t3) (DInterval.ofURat spec.cap3).lo
  | _, _, _, _ => false

/-- Parameterized checker accepting an arbitrary `List UnivBinDI` table so soundness proofs
treat the universal bin table as an opaque bound variable in `MetaM`, while strictly forcing
`a0I` and `sp` before iterating over all 512 bins. -/
def checkHighStripRow4Aux (ubs : List UnivBinDI) (spec : HighStripRowSpec) : Bool :=
  Nat.ble 2 spec.n && URat.leVal spec.ru ⟨3, 1⟩ &&
    spec.cap0.valid && spec.cap1.valid && spec.cap2.valid && spec.cap3.valid &&
    match DInterval.profileA0Checked, computeStripParamsChecked spec.rl spec.ru spec.R with
    | some a0IRaw, some spRaw =>
      forceHighDI a0IRaw fun a0I =>
      forceHighStripParams spRaw fun sp =>
        match computeBucketSqrtG sp.gModHi ⟨10, 1⟩,
              computeBucketSqrtG sp.gModHi ⟨961, 2500⟩,
              computeBucketSqrtG sp.gModHi ⟨196, 625⟩,
              computeBucketSqrtG sp.gModHi ⟨81, 400⟩ with
        | some sG0, some sG1, some sG2, some sG3 =>
          match evalHighBinsSlice
              (evalBinQuadWithUniv a0I sp spec.n sG0 sG1 sG2 sG3) 10 512 ubs with
          | some (midSum, _) => checkHighRowTailAndCaps spec sG0 sG1 sG2 sG3 midSum
          | none => false
        | _, _, _, _ => false
    | _, _ => false

/-- Complete pure-`Bool` checker certifying all 4 `G_skew` caps (`10`, `961/2500`, `196/625`,
`81/400`) of a `HighStripRowSpec` over the pre-evaluated `univHighBins512` literal table. -/
def checkHighStripRow4 (spec : HighStripRowSpec) : Bool :=
  checkHighStripRow4Aux univHighBins512 spec

/-! ### Certified `HighStripRowSpec` Tables for `n = 5, 6, 7, 8, 9` (`16` rows, `64` caps) -/

def highRow_n5_0 : HighStripRowSpec :=
  ⟨5, ⟨1, 1⟩, ⟨11, 10⟩, ⟨11, 5⟩,
   ⟨151193737, 1000000000⟩, ⟨151193737, 1000000000⟩,
   ⟨151193737, 1000000000⟩, ⟨148415058, 1000000000⟩⟩

def highRow_n5_1 : HighStripRowSpec :=
  ⟨5, ⟨11, 10⟩, ⟨23, 20⟩, ⟨47, 20⟩,
   ⟨161998518, 1000000000⟩, ⟨160790009, 1000000000⟩,
   ⟨158096528, 1000000000⟩, ⟨153651224, 1000000000⟩⟩

def highRow_n5_2 : HighStripRowSpec :=
  ⟨5, ⟨23, 20⟩, ⟨237, 200⟩, ⟨49, 20⟩,
   ⟨170885679, 1000000000⟩, ⟨165864694, 1000000000⟩,
   ⟨163104086, 1000000000⟩, ⟨158524149, 1000000000⟩⟩

def highRow_n5_3 : HighStripRowSpec :=
  ⟨5, ⟨237, 200⟩, ⟨6, 5⟩, ⟨99, 40⟩,
   ⟨174252558, 1000000000⟩, ⟨167574604, 1000000000⟩,
   ⟨164785871, 1000000000⟩, ⟨160150927, 1000000000⟩⟩

def highRow_n6_0 : HighStripRowSpec :=
  ⟨6, ⟨1, 1⟩, ⟨11, 10⟩, ⟨23, 10⟩,
   ⟨139387913, 1000000000⟩, ⟨139387913, 1000000000⟩,
   ⟨139387913, 1000000000⟩, ⟨136859962, 1000000000⟩⟩

def highRow_n6_1 : HighStripRowSpec :=
  ⟨6, ⟨11, 10⟩, ⟨23, 20⟩, ⟨12, 5⟩,
   ⟨148735340, 1000000000⟩, ⟨147628213, 1000000000⟩,
   ⟨145168195, 1000000000⟩, ⟨141135747, 1000000000⟩⟩

def highRow_n6_2 : HighStripRowSpec :=
  ⟨6, ⟨23, 20⟩, ⟨237, 200⟩, ⟨5, 2⟩,
   ⟨156518701, 1000000000⟩, ⟨151912782, 1000000000⟩,
   ⟨149395678, 1000000000⟩, ⟨145249334, 1000000000⟩⟩

def highRow_n7_0 : HighStripRowSpec :=
  ⟨7, ⟨1, 1⟩, ⟨11, 10⟩, ⟨23, 10⟩,
   ⟨129807549, 1000000000⟩, ⟨129807549, 1000000000⟩,
   ⟨129807549, 1000000000⟩, ⟨127505011, 1000000000⟩⟩

def highRow_n7_1 : HighStripRowSpec :=
  ⟨7, ⟨11, 10⟩, ⟨23, 20⟩, ⟨12, 5⟩,
   ⟨138077787, 1000000000⟩, ⟨137062872, 1000000000⟩,
   ⟨134813044, 1000000000⟩, ⟨131145475, 1000000000⟩⟩

def highRow_n7_2 : HighStripRowSpec :=
  ⟨7, ⟨23, 20⟩, ⟨237, 200⟩, ⟨5, 2⟩,
   ⟨144982685, 1000000000⟩, ⟨140756388, 1000000000⟩,
   ⟨138457866, 1000000000⟩, ⟨134694465, 1000000000⟩⟩

def highRow_n8_0 : HighStripRowSpec :=
  ⟨8, ⟨1, 1⟩, ⟨11, 10⟩, ⟨23, 10⟩,
   ⟨121866190, 1000000000⟩, ⟨121866190, 1000000000⟩,
   ⟨121866190, 1000000000⟩, ⟨119763603, 1000000000⟩⟩

def highRow_n8_1 : HighStripRowSpec :=
  ⟨8, ⟨11, 10⟩, ⟨23, 20⟩, ⟨12, 5⟩,
   ⟨129295727, 1000000000⟩, ⟨128364362, 1000000000⟩,
   ⟨126303912, 1000000000⟩, ⟨122959951, 1000000000⟩⟩

def highRow_n8_2 : HighStripRowSpec :=
  ⟨8, ⟨23, 20⟩, ⟨237, 200⟩, ⟨5, 2⟩,
   ⟨135511720, 1000000000⟩, ⟨131631368, 1000000000⟩,
   ⟨129529104, 1000000000⟩, ⟨126103265, 1000000000⟩⟩

def highRow_n9_0 : HighStripRowSpec :=
  ⟨9, ⟨1, 1⟩, ⟨11, 10⟩, ⟨23, 10⟩,
   ⟨115141089, 1000000000⟩, ⟨115141089, 1000000000⟩,
   ⟨115141089, 1000000000⟩, ⟨113218672, 1000000000⟩⟩

def highRow_n9_1 : HighStripRowSpec :=
  ⟨9, ⟨11, 10⟩, ⟨23, 20⟩, ⟨12, 5⟩,
   ⟨121885812, 1000000000⟩, ⟨121030935, 1000000000⟩,
   ⟨119142740, 1000000000⟩, ⟨116089349, 1000000000⟩⟩

def highRow_n9_2 : HighStripRowSpec :=
  ⟨9, ⟨23, 20⟩, ⟨237, 200⟩, ⟨5, 2⟩,
   ⟨127543180, 1000000000⟩, ⟨123980249, 1000000000⟩,
   ⟨122056104, 1000000000⟩, ⟨118932468, 1000000000⟩⟩

/-- Lookup table of certified high-frequency strip rows for `n ∈ {5, 6, 7, 8, 9}`. -/
def fiveToNineHighTable : Nat → List HighStripRowSpec
  | 5 => [highRow_n5_0, highRow_n5_1, highRow_n5_2, highRow_n5_3]
  | 6 => [highRow_n6_0, highRow_n6_1, highRow_n6_2]
  | 7 => [highRow_n7_0, highRow_n7_1, highRow_n7_2]
  | 8 => [highRow_n8_0, highRow_n8_1, highRow_n8_2]
  | _ => [highRow_n9_0, highRow_n9_1, highRow_n9_2]

end BerryEsseen
