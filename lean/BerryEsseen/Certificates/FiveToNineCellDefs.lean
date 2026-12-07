module

public import BerryEsseen.Certificates.Data.FiveToNineTransTables
public import BerryEsseen.Certificates.FiveToNineHighDefs

/-!
# Pure Kernel-Executable Whole-Cell Count Certificate Checker for `n = 5..9` (`j:finite:numerical539`)

Implements the strictly forced, modular `Bool` / `Nat` / `URat` / `SInt` / `DInterval` whole-cell
certificate checker (`checkCellTree5To9` and `checkPanelChain5To9`) for `n = 5..9` against
`4097 / 10000 < esseenConstant`:

1. **`Quad4` and `Grid16` (`Fin 4 × Fin 4`) vertex containers:** eliminates dynamic list length
   obligations and aligns 1-to-1 with `signNoise_moments_mem_trapezoid4D`,
   `whole_cell_lagrangian_count_lt`, `rho_ge_r_conc_and_concave`,
   `lagrangianHRho_nonpos_and_concave`, `lagrangianHDef_nonpos_and_concave`, and
   `false_of_all_vertices_pos`.
2. **`O(1)` (`9`-step) table-backed Gaussian & exponential enclosures:** parameterized over
   `tTree : TransBinTree TransNodeDI` and `node512 : TransNodeDI` so `MetaM` never unfolds the
   512-node literal table during soundness proofs.
3. **4-corner LP dual (`rect2d_dual_le` / `rect2d_farkas_false`) & binary `Rect2DTree`:**
   certifies `(a₀, a₁)` inward-width contractions and `(μ₀, μ₁)` third-moment linear forms.
4. **Packed `Nat` bitstream `uStream` decoder (`verifyAllKUStream5To9DI`):** represents the entire
   `(k, u)` phase-subdivision certificate of a `PASS` cell as a single `Nat` literal (`AST size = 1`).
-/

@[expose] public section

namespace BerryEsseen

/-! ## 1. Fixed-Size `Quad4` & `Grid16` (`Fin 4 × Fin 4`) Containers and Interval Helpers -/

/-- Exact 4-tuple indexed by `Fin 4`. -/
structure Quad4 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
deriving Repr, DecidableEq

@[inline] def Quad4.const {α : Type} (c : α) : Quad4 α :=
  ⟨c, c, c, c⟩

def Quad4.get {α : Type} (q : Quad4 α) (i : Fin 4) : α :=
  match i with
  | ⟨0, _⟩ => q.v0
  | ⟨1, _⟩ => q.v1
  | ⟨2, _⟩ => q.v2
  | ⟨_ + 3, _⟩ => q.v3

@[inline] def Quad4.map {α β : Type} (f : α → β) (q : Quad4 α) : Quad4 β :=
  ⟨f q.v0, f q.v1, f q.v2, f q.v3⟩

@[inline] def Quad4.zipWith {α β γ : Type} (f : α → β → γ) (a : Quad4 α) (b : Quad4 β) : Quad4 γ :=
  ⟨f a.v0 b.v0, f a.v1 b.v1, f a.v2 b.v2, f a.v3 b.v3⟩

@[inline] def Quad4.zipWith3 {α β γ δ : Type} (f : α → β → γ → δ)
    (a : Quad4 α) (b : Quad4 β) (c : Quad4 γ) : Quad4 δ :=
  ⟨f a.v0 b.v0 c.v0, f a.v1 b.v1 c.v1, f a.v2 b.v2 c.v2, f a.v3 b.v3 c.v3⟩

@[inline] def Quad4.all {α : Type} (p : α → Bool) (q : Quad4 α) : Bool :=
  p q.v0 && p q.v1 && p q.v2 && p q.v3

def Quad4.forceSInt {β : Type} (q : Quad4 SInt) (k : Quad4 SInt → β) : β :=
  forceHighSInt q.v0 fun s0 =>
  forceHighSInt q.v1 fun s1 =>
  forceHighSInt q.v2 fun s2 =>
  forceHighSInt q.v3 fun s3 =>
    k ⟨s0, s1, s2, s3⟩

@[simp] theorem Quad4.forceSInt_eq {β : Type} (q : Quad4 SInt) (k : Quad4 SInt → β) :
    Quad4.forceSInt q k = k q := by
  rcases q with ⟨_, _, _, _⟩
  simp [Quad4.forceSInt]

/-- Exact `4 × 4` tensor grid indexed by `Fin 4 × Fin 4` (`16` vertices of `T₀ × T₁`). -/
abbrev Grid16 (α : Type) := Quad4 (Quad4 α)

@[inline] def Grid16.const {α : Type} (c : α) : Grid16 α :=
  Quad4.const (Quad4.const c)

@[inline] def Grid16.get {α : Type} (g : Grid16 α) (ij : Fin 4 × Fin 4) : α :=
  Quad4.get (Quad4.get g ij.1) ij.2

@[inline] def Grid16.map {α β : Type} (f : α → β) (g : Grid16 α) : Grid16 β :=
  Quad4.map (Quad4.map f) g

@[inline] def Grid16.zipWith {α β γ : Type} (f : α → β → γ) (a : Grid16 α) (b : Grid16 β) :
    Grid16 γ :=
  Quad4.zipWith (Quad4.zipWith f) a b

@[inline] def Grid16.zipWith3 {α β γ δ : Type} (f : α → β → γ → δ)
    (a : Grid16 α) (b : Grid16 β) (c : Grid16 γ) : Grid16 δ :=
  Quad4.zipWith3 (Quad4.zipWith3 f) a b c

@[inline] def Grid16.product {α β γ : Type} (f : α → β → γ) (t0 : Quad4 α) (t1 : Quad4 β) :
    Grid16 γ :=
  Quad4.map (fun x => Quad4.map (f x) t1) t0

@[inline] def Grid16.all {α : Type} (p : α → Bool) (g : Grid16 α) : Bool :=
  Quad4.all (Quad4.all p) g

def Grid16.forceSInt {β : Type} (g : Grid16 SInt) (k : Grid16 SInt → β) : β :=
  Quad4.forceSInt g.v0 fun r0 =>
  Quad4.forceSInt g.v1 fun r1 =>
  Quad4.forceSInt g.v2 fun r2 =>
  Quad4.forceSInt g.v3 fun r3 =>
    k ⟨r0, r1, r2, r3⟩

@[simp] theorem Grid16.forceSInt_eq {β : Type} (g : Grid16 SInt) (k : Grid16 SInt → β) :
    Grid16.forceSInt g k = k g := by
  rcases g with ⟨_, _, _, _⟩
  simp [Grid16.forceSInt]

def forceBool5To9 {β : Type} (b : Bool) (k : Bool → β) : β :=
  match b with
  | true => k true
  | false => k false

@[simp] theorem forceBool5To9_eq {β : Type} (b : Bool) (k : Bool → β) :
    forceBool5To9 b k = k b := by
  cases b <;> rfl

def forceURat5To9 {β : Type} (u : URat) (k : URat → β) : β :=
  forceHighNat u.num fun n =>
  forceHighNat u.den fun d =>
    k ⟨n, d⟩

@[simp] theorem forceURat5To9_eq {β : Type} (u : URat) (k : URat → β) :
    forceURat5To9 u k = k u := by
  rcases u with ⟨_, _⟩
  simp [forceURat5To9]

def Quad4.forceDI {β : Type} (q : Quad4 DInterval) (k : Quad4 DInterval → β) : β :=
  forceHighDI q.v0 fun d0 =>
  forceHighDI q.v1 fun d1 =>
  forceHighDI q.v2 fun d2 =>
  forceHighDI q.v3 fun d3 =>
    k ⟨d0, d1, d2, d3⟩

@[simp] theorem Quad4.forceDI_eq {β : Type} (q : Quad4 DInterval) (k : Quad4 DInterval → β) :
    Quad4.forceDI q k = k q := by
  rcases q with ⟨_, _, _, _⟩
  simp [Quad4.forceDI]

def Grid16.forceDI {β : Type} (g : Grid16 DInterval) (k : Grid16 DInterval → β) : β :=
  Quad4.forceDI g.v0 fun r0 =>
  Quad4.forceDI g.v1 fun r1 =>
  Quad4.forceDI g.v2 fun r2 =>
  Quad4.forceDI g.v3 fun r3 =>
    k ⟨r0, r1, r2, r3⟩

@[simp] theorem Grid16.forceDI_eq {β : Type} (g : Grid16 DInterval) (k : Grid16 DInterval → β) :
    Grid16.forceDI g k = k g := by
  rcases g with ⟨_, _, _, _⟩
  simp [Grid16.forceDI]

def forceOpt5To9 {α β : Type} (ef : {γ : Type} → α → (α → γ) → γ) :
    Option α → (Option α → β) → β
  | none, k => k none
  | some x, k => ef x fun x' => k (some x')

theorem forceOpt5To9_eq {α β : Type} {ef : {γ : Type} → α → (α → γ) → γ}
    (hef : ∀ {γ : Type} (x : α) (f : α → γ), ef x f = f x)
    (o : Option α) (k : Option α → β) :
    forceOpt5To9 ef o k = k o := by
  cases o with
  | none => rfl
  | some x => simp [forceOpt5To9, hef]

def forceList5To9 {α β : Type} (ef : {γ : Type} → α → (α → γ) → γ) :
    List α → (List α → β) → β
  | [], k => k []
  | x :: xs, k => ef x fun x' => forceList5To9 ef xs fun xs' => k (x' :: xs')

theorem forceList5To9_eq {α β : Type} {ef : {γ : Type} → α → (α → γ) → γ}
    (hef : ∀ {γ : Type} (x : α) (f : α → γ), ef x f = f x) :
    ∀ (xs : List α) (k : List α → β), forceList5To9 ef xs k = k xs
  | [], _ => rfl
  | x :: xs, k => by simp [forceList5To9, hef, forceList5To9_eq hef xs]

@[simp] theorem forceList5To9_id {α β : Type} (xs : List α) (k : List α → β) :
    forceList5To9 (fun x f => f x) xs k = k xs :=
  forceList5To9_eq (fun _ _ => rfl) xs k

/-- Total `Option`-valued list indexing by `Nat`. -/
def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, j + 1 => listGetOpt xs j

/-- Builds `[f idx, f (idx + 1), ..., f (idx + rem - 1)]`. -/
def buildListCountAux {α : Type} (f : Nat → α) : Nat → Nat → List α
  | 0, _ => []
  | rem + 1, idx => f idx :: buildListCountAux f rem (Nat.add idx 1)

/-- Builds `[f 0, f 1, ..., f n]` of length `n + 1`. -/
@[inline] def buildList0ToN {α : Type} (f : Nat → α) (n : Nat) : List α :=
  buildListCountAux f (Nat.add n 1) 0

/-- Point `DInterval` `⟨s, s⟩`. -/
@[inline] def ptDI (s : SInt) : DInterval := ⟨s, s⟩

/-- Exact `DInterval` enclosure of `|x|` for `x ∈ d`. -/
def diAbs5To9 (d : DInterval) : DInterval :=
  if !d.lo.neg then d
  else if d.hi.neg then ⟨⟨false, d.hi.mag⟩, ⟨false, d.lo.mag⟩⟩
  else ⟨SInt.zero, ⟨false, Nat.max d.lo.mag d.hi.mag⟩⟩

/-- Pointwise `max 0` on `DInterval`. -/
@[inline] def diMaxZero5To9 (d : DInterval) : DInterval :=
  ⟨SInt.maxZero d.lo, SInt.maxZero d.hi⟩

/-- Endpointwise `min` on `DInterval`. -/
@[inline] def diMin5To9 (a b : DInterval) : DInterval :=
  ⟨SInt.min a.lo b.lo, SInt.min a.hi b.hi⟩

/-- Endpointwise `max` on `DInterval`. -/
@[inline] def diMax5To9 (a b : DInterval) : DInterval :=
  ⟨SInt.max a.lo b.lo, SInt.max a.hi b.hi⟩

/-- Exact lower bound on `q * y` for `0 ≤ qLo ≤ q ≤ qHi` and `yLo ≤ y`. -/
def mulNonnegIccLoDI (qLo qHi yLo : SInt) : SInt :=
  if !yLo.neg then (DInterval.mul (ptDI qLo) (ptDI yLo)).lo
  else (DInterval.mul (ptDI qHi) (ptDI yLo)).lo

/-- Exact upper bound on `q * y` for `0 ≤ qLo ≤ q ≤ qHi` and `y ≤ yHi`. -/
def mulNonnegIccHiDI (qLo qHi yHi : SInt) : SInt :=
  if !yHi.neg then (DInterval.mul (ptDI qHi) (ptDI yHi)).hi
  else (DInterval.mul (ptDI qLo) (ptDI yHi)).hi

/-- Exact `DInterval` enclosure of `num / den` for `0 < den.lo`. -/
def divIccPosDI (numI denI : DInterval) : DInterval :=
  let invLo := DInterval.invPos (ptDI denI.lo)
  let invHi := DInterval.invPos (ptDI denI.hi)
  DInterval.mul numI ⟨invHi.lo, invLo.hi⟩

/-- Kernel-forced coarse `2^16`-stepping seed finder for integer square root. -/
def isqrtCoarseFast5To9 (fuel : Nat) (n : Nat) (s : Nat) : Nat :=
  match fuel with
  | 0 => s
  | fuel' + 1 =>
    if Nat.ble (Nat.mul s s) n then
      forceHighNat (Nat.mul s 65536) fun s' => isqrtCoarseFast5To9 fuel' n s'
    else s

theorem isqrtCoarseFast5To9_eq (fuel n s : Nat) :
    isqrtCoarseFast5To9 fuel n s = isqrtCoarseAux fuel n s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel' ih =>
    unfold isqrtCoarseFast5To9 isqrtCoarseAux
    simp only [forceHighNat_eq, ih]

/-- Kernel-forced medium `2^4`-stepping refinement for integer square root. -/
def isqrtMidFast5To9 (fuel : Nat) (n : Nat) (s : Nat) : Nat :=
  match fuel with
  | 0 => s
  | fuel' + 1 =>
    forceHighNat (Nat.div s 16) fun s1 =>
    if Nat.ble n (Nat.mul s1 s1) then
      isqrtMidFast5To9 fuel' n s1
    else s

theorem isqrtMidFast5To9_eq (fuel n s : Nat) :
    isqrtMidFast5To9 fuel n s = isqrtMidAux fuel n s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel' ih =>
    unfold isqrtMidFast5To9 isqrtMidAux
    simp only [forceHighNat_eq, ih]

/-- Kernel-forced Heron iteration avoiding `2^fuel` WHNF AST blowup in `prawitz_kernel_rfl`. -/
def isqrtNewtonFast5To9 (fuel : Nat) (n : Nat) (s : Nat) : Nat :=
  match fuel with
  | 0 => s
  | fuel' + 1 =>
    if Nat.beq s 0 then 0
    else
      forceHighNat (Nat.div (Nat.add s (Nat.div n s)) 2) fun s1 =>
      if Nat.ble s s1 then s
      else isqrtNewtonFast5To9 fuel' n s1

theorem isqrtNewtonFast5To9_eq (fuel n s : Nat) :
    isqrtNewtonFast5To9 fuel n s = isqrtNewtonAux fuel n s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel' ih =>
    unfold isqrtNewtonFast5To9 isqrtNewtonAux
    simp only [forceHighNat_eq, ih]

/-- Kernel-forced integer square root equivalent to `isqrtNat`. -/
def isqrtNatFast5To9 (n : Nat) : Nat :=
  if Nat.beq n 0 then 0
  else
    forceHighNat (scaleFloor n) fun q =>
    let s2 :=
      if Nat.ble 144115188075855872 q && Nat.ble q 4611686018427387903 then
        isqrtNewtonFast5To9 10 n 2305843009213693952
      else
        forceHighNat (isqrtCoarseFast5To9 8 n 1) fun s0 =>
        forceHighNat (isqrtMidFast5To9 4 n s0) fun s1 =>
        isqrtNewtonFast5To9 12 n s1
    forceHighNat s2 fun s2F =>
    if Nat.ble (Nat.mul s2F s2F) n then s2F else Nat.sub s2F 1

theorem isqrtNatFast5To9_eq (n : Nat) : isqrtNatFast5To9 n = isqrtNat n := by
  unfold isqrtNatFast5To9 isqrtNat
  simp only [forceHighNat_eq, isqrtCoarseFast5To9_eq, isqrtMidFast5To9_eq, isqrtNewtonFast5To9_eq]

/-- Kernel-forced outward square root equivalent to `DInterval.sqrtChecked`. -/
def sqrtCheckedFast5To9 (a : DInterval) : Option DInterval :=
  if a.nonnegGuard && SInt.ble SInt.zero a.hi then
    forceHighNat (Nat.mul prawitzGridScale a.lo.mag) fun nlo =>
    forceHighNat (Nat.mul prawitzGridScale a.hi.mag) fun nhi =>
    forceHighNat (isqrtNatFast5To9 nlo) fun slo =>
    forceHighNat (Nat.add slo 1) fun slo1 =>
    let shi :=
      if Nat.beq nlo nhi then
        if Nat.beq (Nat.mul slo slo) nlo then slo else slo1
      else if Nat.ble nhi (Nat.mul slo1 slo1) then
        slo1
      else
        let rhi :=
          if !Nat.beq slo 0 && Nat.ble a.hi.mag (Nat.mul 4 a.lo.mag) then
            forceHighNat (Nat.div (Nat.add slo (Nat.div nhi slo)) 2) fun s0 =>
            forceHighNat (isqrtNewtonFast5To9 6 nhi (Nat.add s0 1)) fun s2 =>
            if Nat.ble (Nat.mul s2 s2) nhi then s2 else Nat.sub s2 1
          else
            isqrtNatFast5To9 nhi
        forceHighNat rhi fun rhiF =>
        if Nat.beq (Nat.mul rhiF rhiF) nhi then rhiF else Nat.add rhiF 1
    forceHighNat shi fun shiF =>
    if Nat.ble (Nat.mul slo slo) nlo && Nat.ble nhi (Nat.mul shiF shiF) then
      some ⟨⟨false, slo⟩, ⟨false, shiF⟩⟩
    else none
  else none

theorem sqrtCheckedFast5To9_eq (a : DInterval) :
    sqrtCheckedFast5To9 a = DInterval.sqrtChecked a := by
  unfold sqrtCheckedFast5To9 DInterval.sqrtChecked
  simp only [forceHighNat_eq, isqrtNatFast5To9_eq, isqrtNewtonFast5To9_eq]

theorem mem_sqrtCheckedFast5To9 {a y : DInterval} {x : ℝ}
    (hsqrt : sqrtCheckedFast5To9 a = some y) (ha : a.mem x) :
    y.mem (Real.sqrt x) :=
  DInterval.mem_sqrtChecked (sqrtCheckedFast5To9_eq a ▸ hsqrt) ha

/-- Checked upper bound `SInt` on `x ^ (3 / 2) = x * √x` for `0 ≤ x ≤ xHi`. -/
def rpow32HiCheckedDI (xHi : SInt) : Option SInt :=
  let xh := SInt.maxZero xHi
  Option.bind (sqrtCheckedFast5To9 (ptDI xh)) fun sqI =>
    some (DInterval.mul (ptDI xh) (ptDI sqI.hi)).hi

/-- Reduced-free midpoint `(a + b) / 2` in `URat`? Note: `DInterval.ofURat` depends on `(num, den)`! -/
def uratMidReduced (a b : URat) : URat :=
  let num := Nat.add (Nat.mul a.num b.den) (Nat.mul b.num a.den)
  let den := Nat.mul 2 (Nat.mul a.den b.den)
  let g := Nat.gcd num den
  if Nat.beq g 0 then ⟨0, 1⟩ else ⟨Nat.div num g, Nat.div den g⟩

/-! ## 2. Certified `2^60` Constants & Fast `O(1)` Transcendental Lookups -/

/-- `2^60 / 128 = 2^53 = 9007199254740992`. -/
def gridStep128Mag : Nat := 9007199254740992

/-- `2^60 / 32 = 2^55 = 36028797018963968`. -/
def gridStep32Mag : Nat := 36028797018963968

/-- `2^60 / 4 = 2^58 = 288230376151711744`. -/
def oneQuarterMag5To9 : Nat := 288230376151711744

def target4097Lo : SInt := (DInterval.ofURat ⟨4097, 10000⟩).lo
def sigmaLo5To9I : DInterval := DInterval.ofURat ⟨31622776601, 10000000000⟩
def sigmaHi5To9I : DInterval := DInterval.ofURat ⟨31622776602, 10000000000⟩
def sqrt3Lo5To9I : DInterval := DInterval.ofURat ⟨17320508075, 10000000000⟩
def sqrt3Hi5To9I : DInterval := DInterval.ofURat ⟨17320508076, 10000000000⟩
def kQuarticHi5To9I : DInterval := DInterval.ofURat ⟨48480762114, 10000000000⟩
def ceHi5To9I : DInterval := DInterval.ofURat ⟨4097322, 10000000⟩
def phi0Lo5To9I : DInterval := DInterval.ofURat ⟨39894228, 100000000⟩
def phi0Hi5To9I : DInterval := DInterval.ofURat ⟨39894229, 100000000⟩
def phi1Hi5To9I : DInterval := DInterval.ofURat ⟨24197073, 100000000⟩
def twoDivPiHi5To9I : DInterval := DInterval.ofURat ⟨63661978, 100000000⟩

def sqrtN5To9I (n : Nat) : DInterval :=
  ⟨(DInterval.ofURat (fiveToNineSqrtLo n)).lo, (DInterval.ofURat (fiveToNineSqrtHi n)).hi⟩

@[inline] def lookupTransDI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI) (m : Nat) :
    TransNodeDI :=
  if Nat.blt m 512 then transBinTreeGet tTree 512 m else node512

/-- Fast `O(1)` certified lower bound `SInt` on `gaussianCDF x` for `x ≥ xLo.toReal`. -/
def gaussCDFLoFastDI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI) (xLo : SInt) :
    SInt :=
  if !xLo.neg then
    let m := Nat.div xLo.mag gridStep128Mag
    if Nat.ble 512 m then node512.cdfI.lo
    else
      let rem := Nat.mod xLo.mag gridStep128Mag
      let nd0 := lookupTransDI tTree node512 m
      let nd1 := lookupTransDI tTree node512 (Nat.add m 1)
      let pdf1Lo := SInt.maxZero nd1.pdfI.lo
      let inc := (DInterval.mul (ptDI pdf1Lo) (ptDI ⟨false, rem⟩)).lo
      SInt.add nd0.cdfI.lo inc
  else
    if Nat.beq xLo.mag 0 then (DInterval.ofURat ⟨1, 2⟩).lo
    else
      let m := Nat.div xLo.mag gridStep128Mag
      if Nat.ble 512 m then SInt.zero
      else
        let rem := Nat.mod xLo.mag gridStep128Mag
        let nd0 := lookupTransDI tTree node512 m
        let pdf0Hi := SInt.maxZero nd0.pdfI.hi
        let incHi := (DInterval.mul (ptDI pdf0Hi) (ptDI ⟨false, rem⟩)).hi
        let cdfNegHi := SInt.min (DInterval.ofNat 1).hi (SInt.add nd0.cdfI.hi incHi)
        (DInterval.sub (DInterval.ofNat 1) (ptDI cdfNegHi)).lo

/-- Fast `O(1)` certified `DInterval` enclosure of `gaussianPDFReal 0 1 x` for
`max 0 absLo.toReal ≤ |x| ≤ max 0 absHi.toReal`. -/
def gaussPDFAbsFastDI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (absLo absHi : SInt) : DInterval :=
  let mLo := Nat.div (SInt.maxZero absLo).mag gridStep128Mag
  let pdfHi := (lookupTransDI tTree node512 mLo).pdfI.hi
  let mHiUp := Nat.div (Nat.add (SInt.maxZero absHi).mag (Nat.sub gridStep128Mag 1)) gridStep128Mag
  let pdfLo := if Nat.ble mHiUp 512 then (lookupTransDI tTree node512 mHiUp).pdfI.lo else SInt.zero
  ⟨pdfLo, pdfHi⟩

/-- Fast `O(1)` certified upper bound `SInt` on `Real.exp (-u)` for `u ≥ max 0 uLo.toReal`. -/
def expNegHiFastDI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI) (uLo : SInt) :
    SInt :=
  let u0 := SInt.maxZero uLo
  let m := Nat.div u0.mag gridStep32Mag
  if Nat.ble 512 m then node512.expNegI.hi
  else
    let rem := Nat.mod u0.mag gridStep32Mag
    let dI := ptDI ⟨false, rem⟩
    let fac := DInterval.add (DInterval.sub (DInterval.ofNat 1) dI)
      (DInterval.divNat (DInterval.sq dI) 2)
    let nd := lookupTransDI tTree node512 m
    (DInterval.mul nd.expNegI fac).hi

/-- Fast `O(1)` certified `DInterval` enclosure of `Real.exp u` for `u ∈ uI` (`0 ≤ uI.lo`, `uI.hi < 16`). -/
def expNonnegIvalFastDI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (uI : DInterval) : Option DInterval :=
  cond (uI.nonnegGuard && !uI.hi.neg && Nat.blt uI.hi.mag (Nat.mul 512 gridStep32Mag))
    (let mLo := Nat.div uI.lo.mag gridStep32Mag
     let rLo := Nat.mod uI.lo.mag gridStep32Mag
     let dLo := ptDI ⟨false, rLo⟩
     let facLo := DInterval.add (DInterval.add (DInterval.ofNat 1) dLo)
       (DInterval.divNat (DInterval.sq dLo) 2)
     let loVal := (DInterval.mul (lookupTransDI tTree node512 mLo).expPosI facLo).lo
     let mHi := Nat.div uI.hi.mag gridStep32Mag
     let rHi := Nat.mod uI.hi.mag gridStep32Mag
     let dHi := ptDI ⟨false, rHi⟩
     let dHi2 := DInterval.sq dHi
     let facHi := DInterval.add
       (DInterval.add (DInterval.add (DInterval.ofNat 1) dHi) (DInterval.divNat dHi2 2))
       (DInterval.mul dHi2 dHi)
     let hiVal := (DInterval.mul (lookupTransDI tTree node512 mHi).expPosI facHi).hi
     forceHighDI ⟨loVal, hiVal⟩ fun res => some res)
    none

/-- Fast `O(1)` certified `DInterval` enclosure of `Real.exp (-u)` for `u ∈ uI` (`0 ≤ uI.lo`, `0 ≤ uI.hi`). -/
def expNegIvalFastDI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (uI : DInterval) : Option DInterval :=
  cond (uI.nonnegGuard && !uI.hi.neg)
    (let hiVal := expNegHiFastDI tTree node512 uI.lo
     let mHi := Nat.div uI.hi.mag gridStep32Mag
     if Nat.ble 512 mHi then
       forceHighDI ⟨SInt.zero, hiVal⟩ fun res => some res
     else
       let rHi := Nat.mod uI.hi.mag gridStep32Mag
       let dHi := ptDI ⟨false, rHi⟩
       let dHi2 := DInterval.sq dHi
       let dHi3 := DInterval.mul dHi2 dHi
       let facLo := DInterval.sub
         (DInterval.add (DInterval.sub (DInterval.ofNat 1) dHi) (DInterval.divNat dHi2 2))
         (DInterval.divNat dHi3 6)
       let loVal := SInt.maxZero
         (DInterval.mul (lookupTransDI tTree node512 mHi).expNegI (diMaxZero5To9 facLo)).lo
       forceHighDI ⟨loVal, hiVal⟩ fun res => some res)
    none

/-- Fast `O(1)` enclosure of `Real.exp s.toReal` for `|s.toReal| < 16`. -/
def expSignedPtFastDI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI) (s : SInt) :
    Option DInterval :=
  let uPt := ptDI ⟨false, s.mag⟩
  if s.neg then expNegIvalFastDI tTree node512 uPt
  else expNonnegIvalFastDI tTree node512 uPt

/-- Fast `O(1)` enclosure of `expQuadRemainder s.toReal` (`(exp z - 1 - z) / z^2`). -/
def expQuadRemPtFastDI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI) (s : SInt) :
    Option DInterval :=
  let zPt := ptDI s
  if Nat.blt s.mag oneQuarterMag5To9 then
    let z2 := DInterval.sq zPt
    let z3 := DInterval.mul z2 zPt
    let z4 := DInterval.sq z2
    let poly := DInterval.add
      (DInterval.add (DInterval.add (DInterval.ofURat ⟨1, 2⟩) (DInterval.divNat zPt 6))
        (DInterval.divNat z2 24))
      (DInterval.add (DInterval.divNat z3 120) (DInterval.divNat z4 720))
    let zAbs := ptDI ⟨false, s.mag⟩
    let errHi := (DInterval.divNat (DInterval.pow zAbs 5) 2520).hi
    forceHighDI (diMaxZero5To9 (DInterval.add poly ⟨SInt.negate errHi, errHi⟩)) fun res => some res
  else
    Option.bind (expSignedPtFastDI tTree node512 s) fun eI =>
      let z2 := DInterval.sq zPt
      cond z2.posGuard
        (let num := DInterval.sub (DInterval.sub eI (DInterval.ofNat 1)) zPt
         forceHighDI (diMaxZero5To9 (divIccPosDI num z2)) fun res => some res)
        none

/-- Fast `O(1)` enclosure of `expQuadRemainder z` for `z ∈ zI` (`zI.lo ≤ zI.hi`). -/
def expQuadRemIvalFastDI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (zI : DInterval) : Option DInterval :=
  Option.bind (expQuadRemPtFastDI tTree node512 zI.lo) fun loI =>
  Option.bind (expQuadRemPtFastDI tTree node512 zI.hi) fun hiI =>
    forceHighDI ⟨loI.lo, hiI.hi⟩ fun res => some res

/-! ## 3. Convex Quadratic, Moment Envelopes, Excesses, & 2D Dual/Farkas Evaluators -/

/-- Sound lower bound `SInt` on `min_{x ∈ [sl, su]} (A x^2 + B x)` (`0 < aI.lo`). -/
def convexQuadMinLoDI (aI bI slI suI : DInterval) : Option SInt :=
  cond aI.posGuard
    (let v1 := (DInterval.add (DInterval.mul aI (DInterval.sq slI)) (DInterval.mul bI slI)).lo
     let v2 := (DInterval.add (DInterval.mul aI (DInterval.sq suI)) (DInterval.mul bI suI)).lo
     let vEnd := SInt.min v1 v2
     let twoA := DInterval.mulNat 2 aI
     let fourA := DInterval.mulNat 4 aI
     cond (twoA.posGuard && fourA.posGuard)
       (let xsI := DInterval.mul (DInterval.neg bI) (DInterval.invPos twoA)
        let res :=
          if SInt.ble xsI.hi slI.lo || SInt.ble suI.hi xsI.lo then vEnd
          else
            let vVert := (DInterval.neg (DInterval.divPos (DInterval.sq bI) fourA)).lo
            SInt.min vEnd vVert
        forceHighSInt res fun r => some r)
       none)
    none

/-- Enclosures `(vI, qlI, quI)` of `(p(1 - p), 1 - pu, 1 - pl)` on `[pl, pu]`. -/
def vBounds5To9DI (plU puU : URat) (plI puI : DInterval) : DInterval × DInterval × DInterval :=
  let qlI := DInterval.sub (DInterval.ofNat 1) puI
  let quI := DInterval.sub (DInterval.ofNat 1) plI
  let vPl := DInterval.mul plI quI
  let vPu := DInterval.mul puI qlI
  let vlLo := SInt.min vPl.lo vPu.lo
  let strad := Nat.ble (Nat.mul plU.num 2) plU.den && Nat.ble puU.den (Nat.mul puU.num 2)
  let qtrHi := (DInterval.ofURat ⟨1, 4⟩).hi
  let vuHi := if strad then qtrHi else SInt.min qtrHi (SInt.max vPl.hi vPu.hi)
  (⟨vlLo, vuHi⟩, qlI, quI)

/-- Enclosure of `v * (1 - 2 v)` for `v ∈ vI` (`v ≤ 1 / 4`). -/
def v1m2vBounds5To9DI (vI : DInterval) : DInterval :=
  let vlPt := ptDI vI.lo
  let vuPt := ptDI vI.hi
  let lo := (DInterval.mul vlPt (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 vlPt))).lo
  let hi := (DInterval.mul vuPt (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 vuPt))).hi
  ⟨lo, hi⟩

/-- Enclosure of `p * (1 - p) * (1 - 2 p)` for `p ∈ [pl, pu]`. -/
def vp1m2pBounds5To9DI (plI puI : DInterval) : DInterval :=
  let gPl := DInterval.mul (DInterval.mul plI (DInterval.sub (DInterval.ofNat 1) plI))
    (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 plI))
  let gPu := DInterval.mul (DInterval.mul puI (DInterval.sub (DInterval.ofNat 1) puI))
    (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 puI))
  let s3I : DInterval := ⟨sqrt3Lo5To9I.lo, sqrt3Hi5To9I.hi⟩
  let c1I := DInterval.divNat (DInterval.sub (DInterval.ofNat 3) s3I) 6
  let c2I := DInterval.divNat (DInterval.add (DInterval.ofNat 3) s3I) 6
  let lo0 := SInt.min gPl.lo gPu.lo
  let lo := if SInt.ble plI.lo c2I.hi && SInt.ble c2I.lo puI.hi then
    SInt.min lo0 (DInterval.divNat (DInterval.neg s3I) 18).lo else lo0
  let hi0 := SInt.max gPl.hi gPu.hi
  let hi := if SInt.ble plI.lo c1I.hi && SInt.ble c1I.lo puI.hi then
    SInt.max hi0 (DInterval.divNat s3I 18).hi else hi0
  ⟨lo, hi⟩

/-- Lower bound `SInt` on `bernoulliDefectB sigmaLo p` across `p ∈ [pl, pu]`. -/
def bernoulliDefectSqLb5To9DI (plI puI : DInterval) : SInt :=
  let evalB := fun (xI : DInterval) =>
    let v := DInterval.mul xI (DInterval.sub (DInterval.ofNat 1) xI)
    let inner := DInterval.sub
      (DInterval.add (DInterval.sub sigmaLo5To9I (DInterval.ofNat 1)) (DInterval.mulNat 2 xI))
      (DInterval.mul (DInterval.add (DInterval.mulNat 2 sigmaLo5To9I) (DInterval.ofNat 6)) v)
    (DInterval.mul v inner).lo
  let bL := evalB plI
  let bU := evalB puI
  let wI := DInterval.sub puI plI
  let pen := (DInterval.mul (DInterval.ofURat ⟨11, 10⟩) (DInterval.sq wI)).hi
  SInt.sub (SInt.min bL bU) pen

/-- Minimum of `inwardConcaveF` over the 4 corners of `[a0l, a0u] × [a1l, a1u]`. -/
def inwardConcaveMinLo5To9DI (a0lI a0uI a1lI a1uI : DInterval) : SInt :=
  let fLo := fun (xI yI : DInterval) =>
    let pos := DInterval.add xI yI
    let neg := DInterval.add (DInterval.add (DInterval.sq xI) (DInterval.sq yI)) (DInterval.mul xI yI)
    (DInterval.sub pos neg).lo
  SInt.min (SInt.min (fLo a0lI a1lI) (fLo a0lI a1uI))
    (SInt.min (fLo a0uI a1lI) (fLo a0uI a1uI))

/-- Helper computing `(cConst, B0, B1)` for `coupledTangentRhoExcessLo5To9DI`. -/
def tangentRhoConstAndSlopesDI
    (pmI qmI epI vmI s0mI s1mI s0lI s0uI s1lI s1uI u0I u1I rcapI xM sqXm sqXlo xLo xHi :
      DInterval) : Option (SInt × DInterval × DInterval) :=
  let eightSqXlo := DInterval.mulNat 8 sqXlo
  cond eightSqXlo.posGuard
    (let dX1 := (diAbs5To9 (DInterval.sub xHi xM)).hi
     let dX2 := (diAbs5To9 (DInterval.sub xM xLo)).hi
     let dXMax := ptDI (SInt.max dX1 dX2)
     let remX := DInterval.divPos (DInterval.mulNat 3 (DInterval.sq dXMax)) eightSqXlo
     let v1m2vM := DInterval.mul vmI (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 vmI))
     let oneM2pm := DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 pmI)
     let dv1m2vM := DInterval.mul (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 4 vmI)) oneM2pm
     let threeQmPm := DInterval.mulNat 3 (DInterval.sub qmI pmI)
     let threeHalfRcapSqXm := DInterval.divNat (DInterval.mulNat 3 (DInterval.mul rcapI sqXm)) 2
     let cPMid := DInterval.sub
       (DInterval.add dv1m2vM
         (DInterval.add (DInterval.mul (DInterval.add threeQmPm u0I) s0mI)
           (DInterval.mul (DInterval.sub threeQmPm u1I) s1mI)))
       (DInterval.mul threeHalfRcapSqXm (DInterval.add (DInterval.sub oneM2pm s0mI) s1mI))
     let ds0H := DInterval.divNat (DInterval.sub s0uI s0lI) 2
     let ds1H := DInterval.divNat (DInterval.sub s1uI s1lI) 2
     let tS0 := DInterval.mul (diAbs5To9 (DInterval.add (DInterval.add threeQmPm u0I) threeHalfRcapSqXm)) ds0H
     let tS1 := DInterval.mul (diAbs5To9 (DInterval.sub (DInterval.sub threeQmPm u1I) threeHalfRcapSqXm)) ds1H
     let pErr := DInterval.add
       (DInterval.add (DInterval.mul (diAbs5To9 cPMid) epI) (DInterval.mul epI (DInterval.add tS0 tS1)))
       (DInterval.mul (DInterval.add (DInterval.ofNat 3) (DInterval.mulNat 3 (DInterval.add s0uI s1uI)))
         (DInterval.sq epI))
     let xm32 := DInterval.mul xM sqXm
     let rcapTerm := DInterval.mul rcapI
       (DInterval.add
         (DInterval.sub xm32
           (DInterval.mul (DInterval.divNat (DInterval.mulNat 3 sqXm) 2)
             (DInterval.add (DInterval.mul qmI s0mI) (DInterval.mul pmI s1mI))))
         remX)
     let cConst := (DInterval.sub (DInterval.sub v1m2vM rcapTerm) pErr).lo
     let b0 := DInterval.sub (DInterval.mul qmI (DInterval.sub (DInterval.mulNat 3 pmI) u0I))
       (DInterval.mul threeHalfRcapSqXm qmI)
     let b1 := DInterval.sub (DInterval.mul pmI (DInterval.sub (DInterval.mulNat 3 qmI) u1I))
       (DInterval.mul threeHalfRcapSqXm pmI)
     forceHighSInt cConst fun cC =>
     forceHighDI b0 fun b0' =>
     forceHighDI b1 fun b1' => some (cC, b0', b1'))
    none

/-- Certified lower bound `SInt` on `ρ h^3 - r_cap h^3` (`coupled_tangent_rho_excess_le`). -/
def coupledTangentRhoExcessLo5To9DI
    (plI puI vI qlI quI s0lI s0uI s1lI s1uI u0I u1I rcapI : DInterval) : Option SInt :=
  cond (u0I.posGuard && u1I.posGuard && rcapI.nonnegGuard)
    (let pmI := DInterval.divNat (DInterval.add plI puI) 2
     let qmI := DInterval.sub (DInterval.ofNat 1) pmI
     let epI := DInterval.divNat (DInterval.sub puI plI) 2
     let vmI := DInterval.mul pmI qmI
     let vlEff := SInt.min vI.lo vmI.lo
     let s0mI := DInterval.divNat (DInterval.add s0lI s0uI) 2
     let s1mI := DInterval.divNat (DInterval.add s1lI s1uI) 2
     let xLo := DInterval.add (DInterval.add (ptDI vlEff) (DInterval.mul qlI s0lI)) (DInterval.mul plI s1lI)
     let xHi := DInterval.add (DInterval.add (ptDI vI.hi) (DInterval.mul quI s0uI)) (DInterval.mul puI s1uI)
     let xM := DInterval.add (DInterval.add vmI (DInterval.mul qmI s0mI)) (DInterval.mul pmI s1mI)
     cond (xLo.posGuard && xM.nonnegGuard)
       (Option.bind (sqrtCheckedFast5To9 xM) fun sqXm =>
        Option.bind (sqrtCheckedFast5To9 xLo) fun sqXlo =>
        cond sqXlo.posGuard
          (Option.bind (tangentRhoConstAndSlopesDI pmI qmI epI vmI s0mI s1mI
              s0lI s0uI s1lI s1uI u0I u1I rcapI xM sqXm sqXlo xLo xHi) fun ⟨cConst, b0, b1⟩ =>
           Option.bind (convexQuadMinLoDI (DInterval.divPos qlI u0I) b0 s0lI s0uI) fun q0 =>
           Option.bind (convexQuadMinLoDI (DInterval.divPos plI u1I) b1 s1lI s1uI) fun q1 =>
             forceHighSInt (SInt.add (SInt.add cConst q0) q1) fun r => some r)
          none)
       none)
    none

/-- Certified lower bounds `(scLb, hpLb)` (`defect_rect_lb_and_hp_const_le`). -/
def defectRectLbAndHpConstLo5To9DI
    (plI puI vI qlI quI s0lI s0uI s1lI s1uI a0lI a0uI a1lI a1uI : DInterval) :
    Option (SInt × SInt) :=
  cond (a0uI.posGuard && a1uI.posGuard)
    (let bSigLo := bernoulliDefectSqLb5To9DI plI puI
     let fLo := inwardConcaveMinLo5To9DI a0lI a0uI a1lI a1uI
     let tF := (DInterval.mulNat 6 (ptDI (mulNonnegIccLoDI vI.lo vI.hi fLo))).lo
     let sigP3 := DInterval.add sigmaLo5To9I (DInterval.ofNat 3)
     let sigP7 := DInterval.add sigmaLo5To9I (DInterval.ofNat 7)
     let sigP1 := DInterval.add sigmaLo5To9I (DInterval.ofNat 1)
     let sigP5 := DInterval.add sigmaLo5To9I (DInterval.ofNat 5)
     let sigM1 := DInterval.sub sigmaLo5To9I (DInterval.ofNat 1)
     let c0I := DInterval.sub (DInterval.mul (DInterval.mulNat 3 plI) sigP3) (DInterval.mul sigP7 a0uI)
     let c1I := DInterval.sub (DInterval.mul (DInterval.mulNat 3 qlI) sigP1) (DInterval.mul sigP5 a1uI)
     Option.bind (convexQuadMinLoDI (DInterval.divPos sigP1 a0uI) c0I s0lI s0uI) fun in0 =>
     Option.bind (convexQuadMinLoDI (DInterval.divPos sigM1 a1uI) c1I s1lI s1uI) fun in1 =>
       let t0 := mulNonnegIccLoDI qlI.lo quI.hi in0
       let t1 := mulNonnegIccLoDI plI.lo puI.hi in1
       let hp0CLo := (DInterval.sub (DInterval.mul (DInterval.mulNat 3 plI) sigP3)
         (DInterval.mulNat 6 a0uI)).lo
       let qs0Lo := (DInterval.mul qlI s0lI).lo
       let qs0Hi := (DInterval.mul quI s0uI).hi
       let hp0 := mulNonnegIccLoDI qs0Lo qs0Hi hp0CLo
       let hp1CLo := (DInterval.sub (DInterval.mul (DInterval.mulNat 3 qlI) sigP1)
         (DInterval.mulNat 6 a1uI)).lo
       let ps1Lo := (DInterval.mul plI s1lI).lo
       let ps1Hi := (DInterval.mul puI s1uI).hi
       let hp1 := mulNonnegIccLoDI ps1Lo ps1Hi hp1CLo
       let scLb := SInt.add (SInt.add bSigLo tF) (SInt.add t0 t1)
       let hpLb := SInt.add (SInt.add bSigLo tF) (SInt.add hp0 hp1)
       forceHighSInt scLb fun r1 =>
       forceHighSInt hpLb fun r2 => some (r1, r2))
    none

/-- Certified lower bound `SInt` on `D h^3 - d_cap h^3` (`coupled_defect_excess_le`). -/
def coupledDefectExcessLo5To9DI
    (plI puI vI qlI quI s0lI s0uI s1lI s1uI a0lI a0uI a1lI a1uI dcapI : DInterval) :
    Option SInt :=
  cond (a0uI.posGuard && a1uI.posGuard && dcapI.nonnegGuard)
    (let xLo := DInterval.add (DInterval.add (ptDI vI.lo) (DInterval.mul qlI s0lI)) (DInterval.mul plI s1lI)
     let xHi := DInterval.add (DInterval.add (ptDI vI.hi) (DInterval.mul quI s0uI)) (DInterval.mul puI s1uI)
     let xM := DInterval.divNat (DInterval.add xLo xHi) 2
     cond (xLo.posGuard && xM.nonnegGuard)
       (Option.bind (sqrtCheckedFast5To9 xM) fun sqXm =>
        Option.bind (sqrtCheckedFast5To9 xLo) fun sqXlo =>
        let eightSqXlo := DInterval.mulNat 8 sqXlo
        cond eightSqXlo.posGuard
          (let halfW := DInterval.divNat (DInterval.sub xHi xLo) 2
           let remX := DInterval.divPos (DInterval.mulNat 3 (DInterval.sq halfW)) eightSqXlo
           let xm32 := DInterval.mul xM sqXm
           let rhs0 := (DInterval.mul dcapI
             (DInterval.add
               (DInterval.add xm32
                 (DInterval.divNat (DInterval.mulNat 3 (DInterval.mul sqXm (DInterval.sub (ptDI vI.hi) xM))) 2))
               remX)).hi
           let bSigLo := bernoulliDefectSqLb5To9DI plI puI
           let fLo := inwardConcaveMinLo5To9DI a0lI a0uI a1lI a1uI
           let tF := (DInterval.mulNat 6 (ptDI (mulNonnegIccLoDI vI.lo vI.hi fLo))).lo
           let sigP3 := DInterval.add sigmaLo5To9I (DInterval.ofNat 3)
           let sigP7 := DInterval.add sigmaLo5To9I (DInterval.ofNat 7)
           let sigP1 := DInterval.add sigmaLo5To9I (DInterval.ofNat 1)
           let sigP5 := DInterval.add sigmaLo5To9I (DInterval.ofNat 5)
           let sigM1 := DInterval.sub sigmaLo5To9I (DInterval.ofNat 1)
           let threeHalfDcapSqXm := DInterval.divNat (DInterval.mulNat 3 (DInterval.mul dcapI sqXm)) 2
           let c0I := DInterval.sub (DInterval.mul (DInterval.mulNat 3 plI) sigP3) (DInterval.mul sigP7 a0uI)
           let qc0 : DInterval := ⟨mulNonnegIccLoDI qlI.lo quI.hi c0I.lo, mulNonnegIccHiDI qlI.lo quI.hi c0I.hi⟩
           let b0 := DInterval.sub qc0 (DInterval.mul threeHalfDcapSqXm quI)
           let a0 := DInterval.divPos (DInterval.mul qlI sigP1) a0uI
           let c1I := DInterval.sub (DInterval.mul (DInterval.mulNat 3 qlI) sigP1) (DInterval.mul sigP5 a1uI)
           let pc1 : DInterval := ⟨mulNonnegIccLoDI plI.lo puI.hi c1I.lo, mulNonnegIccHiDI plI.lo puI.hi c1I.hi⟩
           let b1 := DInterval.sub pc1 (DInterval.mul threeHalfDcapSqXm puI)
           let a1 := DInterval.divPos (DInterval.mul plI sigM1) a1uI
           Option.bind (convexQuadMinLoDI a0 b0 s0lI s0uI) fun q0 =>
           Option.bind (convexQuadMinLoDI a1 b1 s1lI s1uI) fun q1 =>
             forceHighSInt (SInt.add (SInt.sub (SInt.add bSigLo tF) rhs0) (SInt.add q0 q1)) fun r =>
               some r)
          none)
       none)
    none

/-- Single-corner evaluator for `evalRect2dDualHi5To9DI`. -/
def evalRect2dDualCornerHiDI
    (a1I b1I rhs1Pt : DInterval) (use2 : Bool) (a2I b2I rhs2Pt : DInterval)
    (cxI cyI cabsPt : DInterval) (sgnPos : Bool) (l1I l2I xc yc : DInterval) : SInt :=
  let xyComb := if sgnPos then DInterval.add xc yc else DInterval.sub xc yc
  let obj := DInterval.add
    (DInterval.add (DInterval.mul cxI xc) (DInterval.mul cyI yc))
    (DInterval.mul cabsPt (diAbs5To9 xyComb))
  let pen1 := DInterval.mul l1I (DInterval.sub (DInterval.add (DInterval.mul a1I xc) (DInterval.mul b1I yc)) rhs1Pt)
  let val1 := DInterval.sub obj pen1
  let val := if use2 then
    let pen2 := DInterval.mul l2I (DInterval.sub (DInterval.add (DInterval.mul a2I xc) (DInterval.mul b2I yc)) rhs2Pt)
    DInterval.sub val1 pen2
  else val1
  val.hi

/-- 4-corner dual upper bound `SInt` matching `rect2d_dual_le`. -/
def evalRect2dDualHi5To9DI
    (xI yI a1I b1I : DInterval) (rhs1Hi : SInt)
    (use2 : Bool) (a2I b2I : DInterval) (rhs2Hi : SInt)
    (cxI cyI : DInterval) (cabsHi : SInt) (sgnPos : Bool) (l1U l2U : URat) : Option SInt :=
  cond (l1U.valid && l2U.valid)
    (let l1I := DInterval.ofURat l1U
     let l2I := DInterval.ofURat l2U
     let xl := ptDI xI.lo
     let xu := ptDI xI.hi
     let yl := ptDI yI.lo
     let yu := ptDI yI.hi
     let rhs1Pt := ptDI rhs1Hi
     let rhs2Pt := ptDI rhs2Hi
     let cabsPt := ptDI (SInt.maxZero cabsHi)
     let v00 := evalRect2dDualCornerHiDI a1I b1I rhs1Pt use2 a2I b2I rhs2Pt cxI cyI cabsPt sgnPos l1I l2I xl yl
     let v01 := evalRect2dDualCornerHiDI a1I b1I rhs1Pt use2 a2I b2I rhs2Pt cxI cyI cabsPt sgnPos l1I l2I xl yu
     let v10 := evalRect2dDualCornerHiDI a1I b1I rhs1Pt use2 a2I b2I rhs2Pt cxI cyI cabsPt sgnPos l1I l2I xu yl
     let v11 := evalRect2dDualCornerHiDI a1I b1I rhs1Pt use2 a2I b2I rhs2Pt cxI cyI cabsPt sgnPos l1I l2I xu yu
     let best := SInt.max (SInt.max (SInt.max v00 v01) v10) v11
     forceHighSInt best fun r => some r)
    none

/-- Single-corner evaluator for `checkRect2dFarkas5To9DI`. -/
def checkRect2dFarkasCornerDI
    (a1I b1I rhs1Pt : DInterval) (use2 : Bool) (a2I b2I rhs2Pt l1I l2I xc yc : DInterval) :
    Bool :=
  let t1 := DInterval.mul l1I (DInterval.sub (DInterval.add (DInterval.mul a1I xc) (DInterval.mul b1I yc)) rhs1Pt)
  let tot := if use2 then
    let t2 := DInterval.mul l2I (DInterval.sub (DInterval.add (DInterval.mul a2I xc) (DInterval.mul b2I yc)) rhs2Pt)
    DInterval.add t1 t2
  else t1
  SInt.blt SInt.zero tot.lo

/-- 4-corner Farkas emptiness check matching `rect2d_farkas_false`. -/
def checkRect2dFarkas5To9DI
    (xI yI a1I b1I : DInterval) (rhs1Hi : SInt)
    (use2 : Bool) (a2I b2I : DInterval) (rhs2Hi : SInt) (l1U l2U : URat) : Bool :=
  l1U.valid && l2U.valid &&
  let l1I := DInterval.ofURat l1U
  let l2I := DInterval.ofURat l2U
  let xl := ptDI xI.lo
  let xu := ptDI xI.hi
  let yl := ptDI yI.lo
  let yu := ptDI yI.hi
  let rhs1Pt := ptDI rhs1Hi
  let rhs2Pt := ptDI rhs2Hi
  checkRect2dFarkasCornerDI a1I b1I rhs1Pt use2 a2I b2I rhs2Pt l1I l2I xl yl &&
  checkRect2dFarkasCornerDI a1I b1I rhs1Pt use2 a2I b2I rhs2Pt l1I l2I xl yu &&
  checkRect2dFarkasCornerDI a1I b1I rhs1Pt use2 a2I b2I rhs2Pt l1I l2I xu yl &&
  checkRect2dFarkasCornerDI a1I b1I rhs1Pt use2 a2I b2I rhs2Pt l1I l2I xu yu

/-! ## 4. High-Frequency Selector, Fourier `K_F / s_F`, Raw Defect Cap `D_cap`, & `Rect2DTree` -/

/-- Enclosure of `signedSecondMoment P` (`β ∈ [-1, 1]`). -/
def betaBounds5To9DI (plI puI vI qlI quI s0lI s0uI s1lI s1uI : DInterval) : Option DInterval :=
  let vpI := vp1m2pBounds5To9DI plI puI
  let h2Lo := (DInterval.add (DInterval.add (ptDI vI.lo) (DInterval.mul qlI s0lI)) (DInterval.mul plI s1lI)).lo
  let h2Hi := (DInterval.add (DInterval.add (ptDI vI.hi) (DInterval.mul quI s0uI)) (DInterval.mul puI s1uI)).hi
  cond (SInt.blt SInt.zero h2Lo && SInt.ble h2Lo h2Hi)
    (let bNumLo := SInt.sub (SInt.add vpI.lo (DInterval.mul plI s1lI).lo) (DInterval.mul quI s0uI).hi
     let bNumHi := SInt.sub (SInt.add vpI.hi (DInterval.mul puI s1uI).hi) (DInterval.mul qlI s0lI).lo
     let qI := divIccPosDI ⟨bNumLo, bNumHi⟩ ⟨h2Lo, h2Hi⟩
     let oneHi := (DInterval.ofNat 1).hi
     forceHighDI ⟨SInt.max (SInt.negate oneHi) qI.lo, SInt.min oneHi qI.hi⟩ fun res => some res)
    none

/-- Selects `(R_urat, I_high_hi)` from `fiveToNineHighTable n`. -/
def selectRFromRows (ruCHi : SInt) (dfltR : URat) : List HighStripRowSpec → URat
  | [] => dfltR
  | r :: rs =>
    if SInt.ble ruCHi (DInterval.ofURat r.ru).lo then r.R
    else selectRFromRows ruCHi dfltR rs

def rowCapByBucket (row : HighStripRowSpec) (bIdx : Nat) : URat :=
  match bIdx with
  | 6 => row.cap3
  | 5 => row.cap2
  | 4 => row.cap1
  | _ => row.cap0

def maxIhighOverRows (rlLo ruCHi : SInt) (bIdx : Nat) : List HighStripRowSpec → Option SInt
  | [] => none
  | row :: rs =>
    let rlSI := DInterval.ofURat row.rl
    let ruSI := DInterval.ofURat row.ru
    let rest := maxIhighOverRows rlLo ruCHi bIdx rs
    if !SInt.blt ruCHi rlSI.lo && !SInt.blt ruSI.hi rlLo then
      let ch := (DInterval.ofURat (rowCapByBucket row bIdx)).hi
      match rest with
      | none => some ch
      | some prev => some (SInt.max ch prev)
    else rest

def selectRAndIhigh5To9DI (n : Nat) (rlLo ruCHi gHiAbs : SInt) : Option (URat × SInt) :=
  let rows := fiveToNineHighTable n
  let dfltR : URat := if Nat.beq n 5 then ⟨99, 40⟩ else ⟨5, 2⟩
  let rUrat := selectRFromRows ruCHi dfltR rows
  let bIdx : Nat :=
    if SInt.ble gHiAbs (DInterval.ofURat ⟨9, 20⟩).lo then 6
    else if SInt.ble gHiAbs (DInterval.ofURat ⟨14, 25⟩).lo then 5
    else if SInt.ble gHiAbs (DInterval.ofURat ⟨31, 50⟩).lo then 4
    else 3
  Option.bind (maxIhighOverRows rlLo ruCHi bIdx rows) fun iHi =>
    forceHighSInt iHi fun ih => some (rUrat, ih)

/-- Radial moment caps `(M_4, M_5)` for `|X| ≤ R` and `E|X|^3 ≤ ru`. -/
def compRadialM4M5DI (rI ruI : DInterval) : Option (DInterval × DInterval) :=
  let ruM1 := diMaxZero5To9 (DInterval.sub ruI (DInterval.ofNat 1))
  let rPHalf := DInterval.add rI (DInterval.ofURat ⟨1, 2⟩)
  cond rPHalf.posGuard
    (let m4a := DInterval.mul rI ruI
     let m4b := DInterval.add (DInterval.ofNat 1)
       (DInterval.mul (DInterval.divPos (DInterval.sq (DInterval.add rI (DInterval.ofNat 1))) rPHalf) ruM1)
     let m4I := diMin5To9 m4a m4b
     let r2 := DInterval.sq rI
     let r3 := DInterval.mul r2 rI
     let num5 := DInterval.add
       (DInterval.add (DInterval.add r3 (DInterval.mulNat 2 r2)) (DInterval.mulNat 3 rI))
       (DInterval.ofURat ⟨3, 2⟩)
     let m5a := DInterval.mul rI m4I
     let m5b := DInterval.add (DInterval.ofNat 1) (DInterval.mul (DInterval.divPos num5 rPHalf) ruM1)
     let m5I := diMin5To9 m5a m5b
     forceHighDI m4I fun m4' =>
     forceHighDI m5I fun m5' => some (m4', m5'))
    none

/-- Computes `(A_hi, Z_hi, M6_hi)` for `cellKFsF5To9DI`. -/
def cellAzm6BoundsDI (rI m4I m5I gI glI g2 : DInterval) : Option (SInt × SInt × SInt) :=
  if SInt.blt m4I.hi (DInterval.ofNat 3).lo &&
      SInt.blt g2.hi (DInterval.ofNat 2).lo &&
      SInt.blt (DInterval.mulNat 2 gI).hi rI.lo then
    let aHi := (DInterval.divNat (DInterval.sub (DInterval.ofNat 2) (DInterval.sq glI)) 24).hi
    let rSubG := DInterval.sub rI gI
    let twoRSubG := DInterval.mulNat 2 rSubG
    cond twoRSubG.posGuard
      (let tenM2M4 := DInterval.sub (DInterval.ofNat 10) (DInterval.mulNat 2 m4I)
       let tStarI := diMin5To9 gI (DInterval.divPos tenM2M4 twoRSubG)
       let zQuad := DInterval.sub
         (DInterval.add (DInterval.mul rI (DInterval.sub m4I (DInterval.ofNat 1)))
           (DInterval.mul tenM2M4 tStarI))
         (DInterval.mul rSubG (DInterval.sq tStarI))
       let zHi := SInt.maxZero
         (DInterval.divNat (diMin5To9 (DInterval.add m5I (DInterval.mulNat 10 gI)) zQuad) 120).hi
       let r2 := DInterval.sq rI
       let polyC := DInterval.add
         (DInterval.add (DInterval.add r2 (DInterval.mulNat 2 (DInterval.mul rI gI)))
           (DInterval.mulNat 3 g2))
         (DInterval.ofNat 2)
       let m4Ex := diMaxZero5To9 (DInterval.sub (DInterval.sub m4I (DInterval.ofNat 1)) (DInterval.sq glI))
       let m6b := DInterval.add
         (DInterval.add (DInterval.add (DInterval.ofNat 1) (DInterval.mulNat 3 g2)) (DInterval.sq g2))
         (DInterval.mul polyC m4Ex)
       let m6Hi := SInt.min (DInterval.mul rI m5I).hi m6b.hi
       some (aHi, zHi, m6Hi))
      none
  else
    let aHi := (DInterval.divNat (diMax5To9 (DInterval.ofNat 2) (DInterval.sub m4I (DInterval.ofNat 3))) 24).hi
    let zHi := (DInterval.divNat (DInterval.add (DInterval.mulNat 10 gI) m5I) 120).hi
    let m6Hi := (DInterval.mul (DInterval.sq rI) m4I).hi
    some (aHi, zHi, m6Hi)

/-- Paired Fourier `(K_F, s_F, M_4)` upper bounds (`abs_fourierRemainderE_le_paired_finite_cell`). -/
def cellKFsF5To9DI (n : Nat) (ruCHi : SInt) (rUrat : URat) (gLoAbs gHiAbs iHighHi : SInt) :
    Option (SInt × SInt × SInt) :=
  cond rUrat.valid
    (let rI := DInterval.ofURat rUrat
     let ruI := ptDI ruCHi
     Option.bind (compRadialM4M5DI rI ruI) fun ⟨m4I, m5I⟩ =>
       let gS := SInt.min ruCHi gHiAbs
       let gI := ptDI gS
       let glI := ptDI (SInt.maxZero (SInt.min gS gLoAbs))
       let g2 := DInterval.sq gI
       Option.bind (cellAzm6BoundsDI rI m4I m5I gI glI g2) fun ⟨aHi, zHi, m6Hi⟩ =>
         let aPt := ptDI aHi
         let zPt := ptDI zHi
         let m6Pt := ptDI m6Hi
         let eCube := DInterval.pow (DInterval.add (DInterval.ofURat ⟨1, 2⟩) (DInterval.divNat g2 144)) 3
         let eHi := (DInterval.add (DInterval.add (DInterval.divNat m6Pt 720) (DInterval.divNat g2 72))
           (DInterval.divNat eCube 5)).hi
         let ePt := ptDI eHi
         let bHi := (DInterval.add (DInterval.add aPt (DInterval.divNat zPt 2)) (DInterval.divNat ePt 4)).hi
         let bPt := ptDI bHi
         let sqnI := sqrtN5To9I n
         let sqnHiPt := ptDI sqnI.hi
         let sqnLoPt := ptDI sqnI.lo
         cond sqnLoPt.posGuard
           (let lgmSpec := fiveToNineLGMCaps n
            let lgm0 := DInterval.ofURat lgmSpec.lg2_nm1
            let lgm1 := DInterval.ofURat lgmSpec.lg4_nm1
            let lgm2 := DInterval.ofURat lgmSpec.lg6_n
            let lgm3 := DInterval.ofURat lgmSpec.lg4_n
            let lgm4 := DInterval.ofURat lgmSpec.lg3_nm1
            let lgm5 := DInterval.ofURat lgmSpec.lg5_min
            let nn1 := Nat.mul n (Nat.sub n 1)
            let n2 := Nat.mul n n
            let n3 := Nat.mul n2 n
            let tL0_1 := DInterval.mulNat n (DInterval.mul zPt lgm0)
            let tL0_2 := DInterval.mul (DInterval.divNat (DInterval.mulNat nn1 (DInterval.mul aPt gI)) 6) lgm1
            let tL0_3 := DInterval.mul (DInterval.divNat (DInterval.mulNat n3 (DInterval.pow gI 3)) 1296) lgm2
            let l0Hi := (DInterval.mul sqnHiPt (DInterval.add (DInterval.add tL0_1 tL0_2) tL0_3)).hi
            let tLH_1 := DInterval.mulNat n (DInterval.mul aPt lgm0)
            let tLH_2 := DInterval.mul (DInterval.divNat (DInterval.mulNat n2 g2) 72) lgm3
            let lhHi := (DInterval.mul sqnHiPt (DInterval.add tLH_1 tLH_2)).hi
            let tL2_1 := DInterval.mulNat n (DInterval.mul ePt lgm4)
            let tL2_2 := DInterval.mul (DInterval.divNat (DInterval.mulNat nn1 (DInterval.sq bPt)) 2) lgm5
            let l2Hi := (DInterval.mulNat n (DInterval.add tL2_1 tL2_2)).hi
            let innerKF := DInterval.add
              (DInterval.add (ptDI l0Hi) (DInterval.mul sqnHiPt (ptDI iHighHi)))
              (DInterval.divPos (ptDI l2Hi) sqnLoPt)
            let kfHi := (DInterval.mul twoDivPiHi5To9I innerKF).hi
            let sfHi := (DInterval.mul twoDivPiHi5To9I (ptDI lhHi)).hi
            forceHighSInt kfHi fun kf =>
            forceHighSInt sfHi fun sf =>
            forceHighSInt m4I.hi fun m4 => some (kf, sf, m4))
           none)
    none

/-- Upper bound `SInt` on `a * b` over `[aLo, aHi] × [bLo, bHi]`. -/
def jointProdHi5To9DI (aLo aHi bLo bHi : SInt) : SInt :=
  let p1 := (DInterval.mul (ptDI aLo) (ptDI bLo)).hi
  let p2 := (DInterval.mul (ptDI aLo) (ptDI bHi)).hi
  let p3 := (DInterval.mul (ptDI aHi) (ptDI bLo)).hi
  let p4 := (DInterval.mul (ptDI aHi) (ptDI bHi)).hi
  SInt.max (SInt.max p1 p2) (SInt.max p3 p4)

/-- Lower bound `SInt` on `(max 0 b)^2 / a` when `0 < a` (`0` otherwise). -/
def sidePriceLo5To9DI (aI bI : DInterval) : SInt :=
  if aI.posGuard then (DInterval.divPos (DInterval.sq (diMaxZero5To9 bI)) aI).lo else SInt.zero

/-- Helper computing `(A1_pt, kLo_s, kHi_s)` for `rawCapBoxWithJ5To9DI`. -/
def rawCapA1AndKBoundsDI (rI : DInterval) (rlLo ruHi : SInt) (bI gI : DInterval) (dLbLo : SInt) :
    Option (DInterval × SInt × SInt) :=
  let rlPt := ptDI rlLo
  let ruPt := ptDI ruHi
  let blPt := ptDI bI.lo
  let buPt := ptDI bI.hi
  let glPt := ptDI gI.lo
  let guPt := ptDI gI.hi
  let rbLo := SInt.min (DInterval.mul rlPt blPt).lo (DInterval.mul ruPt blPt).lo
  let rbHi := SInt.max (DInterval.mul rlPt buPt).hi (DInterval.mul ruPt buPt).hi
  let distLo := SInt.maxZero (SInt.max (SInt.sub gI.lo rbHi) (SInt.sub rbLo gI.hi))
  let gamPotHi := (DInterval.divNat (DInterval.sq (diMaxZero5To9 (DInterval.sub rI rlPt))) 8).hi
  let prodBgHi := jointProdHi5To9DI bI.lo bI.hi gI.lo gI.hi
  let jDefHi := (DInterval.divNat
    (DInterval.sub (DInterval.sub (DInterval.mul (DInterval.add (DInterval.ofNat 3) sigmaHi5To9I) ruPt) glPt)
      (ptDI dLbLo)) 3).hi
  let jHi := SInt.maxZero (SInt.min (DInterval.add ruPt (DInterval.ofNat 1)).hi jDefHi)
  let coefJHi := SInt.maxZero
    (DInterval.add (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) buPt)
      (DInterval.mul (DInterval.ofURat ⟨3, 8⟩) (DInterval.sq ruPt))).hi
  let t1 := (DInterval.mul (ptDI coefJHi) (ptDI jHi)).hi
  let t2 := (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) (ptDI prodBgHi)).hi
  let t3 := (DInterval.mul (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) (ptDI gamPotHi))
    (diMaxZero5To9 (DInterval.sub ruPt glPt))).hi
  let t4 := (DInterval.divNat (DInterval.pow ruPt 3) 4).hi
  let t5 := (DInterval.divNat rlPt 2).lo
  let t6 := (DInterval.divNat (DInterval.sq (ptDI distLo)) 4).lo
  let a1Hi := SInt.sub (SInt.sub (SInt.add (SInt.add t1 t2) (SInt.add t3 t4)) t5) t6
  let rPHalf := DInterval.add rI (DInterval.ofURat ⟨1, 2⟩)
  cond rPHalf.posGuard
    (let cRadNum := DInterval.mul rI
       (DInterval.sub (DInterval.add rI (DInterval.ofNat 2)) (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) rlPt))
     let cRadHi := (DInterval.mul (DInterval.divPos (diMaxZero5To9 cRadNum) rPHalf)
       (diMaxZero5To9 (DInterval.sub ruPt (DInterval.ofNat 1)))).hi
     let prodRgHi := jointProdHi5To9DI rlLo ruHi gI.lo gI.hi
     let prodRngHi := jointProdHi5To9DI rlLo ruHi (SInt.negate gI.hi) (SInt.negate gI.lo)
     let spLo := sidePriceLo5To9DI (DInterval.divNat (DInterval.add (DInterval.ofNat 1) buPt) 2)
       (DInterval.divNat (DInterval.add rlPt glPt) 2)
     let kLoA := SInt.sub (DInterval.mulNat 3 (ptDI (SInt.negate rbHi))).lo cRadHi
     let kLoB := SInt.sub
       (SInt.sub (SInt.sub spLo (DInterval.divNat (DInterval.mul rI (diMaxZero5To9 (DInterval.sub ruPt glPt))) 2).hi)
         (DInterval.mulNat 3 buPt).hi)
       (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) (ptDI prodRgHi)).hi
     let kLoS := SInt.max kLoA kLoB
     let spHi := sidePriceLo5To9DI (DInterval.divNat (DInterval.sub (DInterval.ofNat 1) blPt) 2)
       (DInterval.divNat (DInterval.sub rlPt guPt) 2)
     let kHiA := SInt.add (DInterval.mulNat 3 (ptDI (SInt.negate rbLo))).hi cRadHi
     let kHiB := SInt.add
       (SInt.sub (SInt.sub (DInterval.divNat (DInterval.mul rI (diMaxZero5To9 (DInterval.add ruPt guPt))) 2).hi spHi)
         (DInterval.mulNat 3 blPt).lo)
       (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) (ptDI prodRngHi)).hi
     let kHiS := SInt.min kHiA kHiB
     forceHighDI (ptDI a1Hi) fun a1Pt =>
     forceHighSInt kLoS fun kL =>
     forceHighSInt kHiS fun kH => some (a1Pt, kL, kH))
    none

/-- Evaluates one `c` endpoint (`4097/10000` or `501/1000`) for `rawCapBoxWithJ5To9DI`. -/
def rawCapEvalOneCDI (n : Nat) (cI a1Pt : DInterval) (rlLo ruHi gLo kfHi sfHi kLoS kHiS vHi : SInt) :
    Option SInt :=
  let uv0 := DInterval.neg (DInterval.ofURat ⟨1, 2⟩)
  let uv1 := ptDI vHi
  let k0 := ptDI kLoS
  let k1 := ptDI kHiS
  let psi0 := DInterval.zero
  let psi1 := DInterval.ofURat ⟨2, 5⟩
  let ab := fun (kP uvP psiP : DInterval) =>
    (diAbs5To9 (DInterval.add (DInterval.mul cI kP) (DInterval.mul psiP uvP))).hi
  let bLinHi := SInt.max
    (SInt.max (SInt.max (SInt.max SInt.zero (ab k0 uv0 psi0)) (ab k0 uv0 psi1))
      (SInt.max (ab k0 uv1 psi0) (ab k0 uv1 psi1)))
    (SInt.max (SInt.max (ab k1 uv0 psi0) (ab k1 uv0 psi1))
      (SInt.max (ab k1 uv1 psi0) (ab k1 uv1 psi1)))
  let numSq := DInterval.sq (DInterval.add (ptDI bLinHi) (ptDI sfHi))
  let glNeg := ptDI (SInt.min SInt.zero gLo)
  let evalR := fun (rS : SInt) =>
    let rPt := ptDI rS
    let qCurv := DInterval.add (DInterval.mul cI rPt) (DInterval.mul (DInterval.ofURat ⟨1, 5⟩) glNeg)
    let fourQ := DInterval.mulNat 4 qCurv
    cond (qCurv.posGuard && fourQ.posGuard)
      (let sqCap := DInterval.add (DInterval.add (ptDI kfHi) (DInterval.mul cI a1Pt))
         (DInterval.divPos numSq fourQ)
       let rhsLic := DInterval.mulNat n (DInterval.mul cI rPt)
       cond (SInt.blt sqCap.hi rhsLic.lo)
         (some (DInterval.sub sqCap (DInterval.mulNat n (DInterval.mul (DInterval.sub cI ceHi5To9I) rPt))).hi)
         none)
      none
  Option.bind (evalR rlLo) fun net1 =>
  Option.bind (evalR ruHi) fun net2 =>
    some (SInt.max net1 net2)

/-- Certified `supportGapDefect P ≤ D_cap` upper bound (`supportGapDefect_le_of_attains_box`). -/
def rawCapBoxWithJ5To9DI (n : Nat) (rlLo ruHi : SInt) (bI gI : DInterval)
    (rUrat : URat) (kfHi sfHi m4Hi dLbLo : SInt) : Option SInt :=
  cond (rUrat.valid && Nat.ble 1 n)
    (let rI := DInterval.ofURat rUrat
     Option.bind (rawCapA1AndKBoundsDI rI rlLo ruHi bI gI dLbLo) fun ⟨a1Pt, kLoS, kHiS⟩ =>
       let vHi := (DInterval.sub (DInterval.divNat (DInterval.mulNat 2 (ptDI m4Hi)) 3)
         (DInterval.ofURat ⟨1, 2⟩)).hi
       Option.bind (rawCapEvalOneCDI n (DInterval.ofURat ⟨4097, 10000⟩) a1Pt rlLo ruHi gI.lo kfHi sfHi kLoS kHiS vHi) fun n1 =>
       Option.bind (rawCapEvalOneCDI n (DInterval.ofURat ⟨501, 1000⟩) a1Pt rlLo ruHi gI.lo kfHi sfHi kLoS kHiS vHi) fun n2 =>
         let bestNet := SInt.max SInt.zero (SInt.max n1 n2)
         cond phi0Lo5To9I.posGuard
           (let dcapI := DInterval.divNat
              (DInterval.divPos (DInterval.mulNat 6 (ptDI bestNet)) phi0Lo5To9I) n
            forceHighSInt dcapI.hi fun r => some r)
           none)
    none

/-- Binary partition certificate over `[l0, u0] × [l1, u1]` for `(a₀, a₁)` narrowing. -/
inductive Rect2DTree where
  | splitA0 (cut : URat) (left right : Rect2DTree)
  | splitA1 (cut : URat) (left right : Rect2DTree)
  | pruneOut
  | pruneRho
  | pruneDef
  | keep
deriving Repr, DecidableEq

/-- Verifies a `Rect2DTree` proving `(a₀, a₁) ∈ [newA0Min, newA0Max] × [newA1Min, newA1Max]`
and `newDLb ≤ D`. -/
def checkRect2dTree5To9DI (tree : Rect2DTree)
    (plI puI vI qlI quI s0lI s0uI s1lI s1uI : DInterval)
    (o0uHi o1uHi : SInt) (rcapI : DInterval) (hasDcap : Bool) (dcapHi : SInt)
    (l0U u0U l1U u1U newA0MinU newA0MaxU newA1MinU newA1MaxU newDLbU : URat) : Bool :=
  match tree with
  | .splitA0 cutU left right =>
    cutU.valid && URat.leVal l0U cutU && URat.leVal cutU u0U &&
    checkRect2dTree5To9DI left plI puI vI qlI quI s0lI s0uI s1lI s1uI
      o0uHi o1uHi rcapI hasDcap dcapHi l0U cutU l1U u1U
      newA0MinU newA0MaxU newA1MinU newA1MaxU newDLbU &&
    checkRect2dTree5To9DI right plI puI vI qlI quI s0lI s0uI s1lI s1uI
      o0uHi o1uHi rcapI hasDcap dcapHi cutU u0U l1U u1U
      newA0MinU newA0MaxU newA1MinU newA1MaxU newDLbU
  | .splitA1 cutU left right =>
    cutU.valid && URat.leVal l1U cutU && URat.leVal cutU u1U &&
    checkRect2dTree5To9DI left plI puI vI qlI quI s0lI s0uI s1lI s1uI
      o0uHi o1uHi rcapI hasDcap dcapHi l0U u0U l1U cutU
      newA0MinU newA0MaxU newA1MinU newA1MaxU newDLbU &&
    checkRect2dTree5To9DI right plI puI vI qlI quI s0lI s0uI s1lI s1uI
      o0uHi o1uHi rcapI hasDcap dcapHi l0U u0U cutU u1U
      newA0MinU newA0MaxU newA1MinU newA1MaxU newDLbU
  | .pruneOut =>
    let u0I := DInterval.ofURat u0U
    let u1I := DInterval.ofURat u1U
    SInt.blt (DInterval.mul (ptDI (SInt.maxZero o0uHi)) u0I).hi s0lI.lo ||
    SInt.blt (DInterval.mul (ptDI (SInt.maxZero o1uHi)) u1I).hi s1lI.lo
  | .pruneRho =>
    let u0I := DInterval.ofURat u0U
    let u1I := DInterval.ofURat u1U
    match coupledTangentRhoExcessLo5To9DI plI puI vI qlI quI s0lI s0uI s1lI s1uI u0I u1I rcapI with
    | none => false
    | some ex => SInt.blt SInt.zero ex
  | .pruneDef =>
    hasDcap && !dcapHi.neg &&
    let l0I := DInterval.ofURat l0U
    let u0I := DInterval.ofURat u0U
    let l1I := DInterval.ofURat l1U
    let u1I := DInterval.ofURat u1U
    match coupledDefectExcessLo5To9DI plI puI vI qlI quI s0lI s0uI s1lI s1uI l0I u0I l1I u1I (ptDI dcapHi) with
    | none => false
    | some ex => SInt.blt SInt.zero ex
  | .keep =>
    newA0MinU.valid && newA0MaxU.valid && newA1MinU.valid && newA1MaxU.valid && newDLbU.valid &&
    URat.leVal newA0MinU l0U && URat.leVal u0U newA0MaxU &&
    URat.leVal newA1MinU l1U && URat.leVal u1U newA1MaxU &&
    if Nat.beq newDLbU.num 0 then true
    else
      let l0I := DInterval.ofURat l0U
      let u0I := DInterval.ofURat u0U
      let l1I := DInterval.ofURat l1U
      let u1I := DInterval.ofURat u1U
      match coupledDefectExcessLo5To9DI plI puI vI qlI quI s0lI s0uI s1lI s1uI
          l0I u0I l1I u1I (DInterval.ofURat newDLbU) with
      | none => false
      | some ex => SInt.ble SInt.zero ex

/-! ## 5. Refinement Step Verifier (`MuHalfplanesDI`, `RefineStepSpec`, `verifyRefineSteps5To9DI`) -/

/-- Enclosures and halfplane coefficients over `[μ0Lo, μ0Hi] × [μ1Lo, μ1Hi]`. -/
structure MuHalfplanesDI where
  o0uHi : SInt
  o1uHi : SInt
  a0MaxPt : DInterval
  a1MaxPt : DInterval
  mu0I : DInterval
  mu1I : DInterval
  pmI : DInterval
  qmI : DInterval
  epI : DInterval
  v1m2vI : DInterval
  a1Hp : DInterval
  b1Hp : DInterval
  rhsRhoHi : SInt
  a2Hp : DInterval
  b2Hp : DInterval
  rhsDefHi : SInt
deriving Repr, DecidableEq

/-- Computes `MuHalfplanesDI` matching `compute_mu_box_and_halfplanes_di`. -/
def computeMuBoxAndHalfplanes5To9DI
    (plI puI vI qlI quI s0lI s0uI s1lI s1uI huPt : DInterval)
    (rUrat a0MinU a0MaxU a1MinU a1MaxU : URat)
    (rcapI : DInterval) (hasDcap : Bool) (dcapHi : SInt) : Option MuHalfplanesDI :=
  cond (rUrat.valid && a0MinU.valid && a0MaxU.valid && a1MinU.valid && a1MaxU.valid)
    (let rI := DInterval.ofURat rUrat
     let o0uHi := (DInterval.sub (DInterval.mul huPt rI) plI).hi
     let o1uHi := (DInterval.sub (DInterval.mul huPt rI) qlI).hi
     cond (!SInt.blt o0uHi SInt.zero && !SInt.blt o1uHi SInt.zero)
       (let o0uPt := ptDI o0uHi
        let o1uPt := ptDI o1uHi
        let a0MaxI := DInterval.ofURat a0MaxU
        let a1MaxI := DInterval.ofURat a1MaxU
        let a0MaxPt := ptDI a0MaxI.hi
        let a1MaxPt := ptDI a1MaxI.hi
        let mu0Lo := if SInt.blt SInt.zero o0uHi then
          (DInterval.sub (DInterval.divPos (DInterval.sq s0lI) o0uPt) (DInterval.mul o0uPt s0uI)).lo
          else SInt.zero
        let mu0Hi := if a0MaxPt.posGuard then
          (DInterval.sub (DInterval.mul a0MaxPt s0uI) (DInterval.divPos (DInterval.sq s0lI) a0MaxPt)).hi
          else SInt.zero
        let mu1Lo := if a1MaxPt.posGuard then
          (DInterval.sub (DInterval.divPos (DInterval.sq s1lI) a1MaxPt) (DInterval.mul a1MaxPt s1uI)).lo
          else SInt.zero
        let mu1Hi := if SInt.blt SInt.zero o1uHi then
          (DInterval.sub (DInterval.mul o1uPt s1uI) (DInterval.divPos (DInterval.sq s1lI) o1uPt)).hi
          else SInt.zero
        cond (!SInt.blt mu0Hi mu0Lo && !SInt.blt mu1Hi mu1Lo)
          (let pmI := DInterval.divNat (DInterval.add plI puI) 2
           let qmI := DInterval.sub (DInterval.ofNat 1) pmI
           let epI := DInterval.divNat (DInterval.sub puI plI) 2
           let v1m2vI := v1m2vBounds5To9DI vI
           let hu3Hi := (DInterval.pow huPt 3).hi
           let sumAbsMax := SInt.max
             (diAbs5To9 (DInterval.add (ptDI mu0Lo) (ptDI mu1Lo))).hi
             (diAbs5To9 (DInterval.add (ptDI mu0Hi) (ptDI mu1Hi))).hi
           let rhsRhoHi := SInt.add
             (SInt.sub (SInt.sub (DInterval.mul rcapI (ptDI hu3Hi)).hi v1m2vI.lo)
               (DInterval.mulNat 3 (DInterval.mul (ptDI vI.lo) (DInterval.add s0lI s1lI))).lo)
             (DInterval.mul epI (ptDI sumAbsMax)).hi
           let a1Hp := DInterval.neg qmI
           let b1Hp := pmI
           if hasDcap then
             let a0MinI := DInterval.ofURat a0MinU
             let a1MinI := DInterval.ofURat a1MinU
             Option.bind (defectRectLbAndHpConstLo5To9DI plI puI vI qlI quI
                 s0lI s0uI s1lI s1uI a0MinI a0MaxI a1MinI a1MaxI) fun ⟨_, cHpLo⟩ =>
               let sigP1 := DInterval.add sigmaLo5To9I (DInterval.ofNat 1)
               let sigM1 := DInterval.sub sigmaLo5To9I (DInterval.ofNat 1)
               let m0Abs := SInt.max ⟨false, mu0Lo.mag⟩ ⟨false, mu0Hi.mag⟩
               let m1Abs := SInt.max ⟨false, mu1Lo.mag⟩ ⟨false, mu1Hi.mag⟩
               let errHpHi := (DInterval.mul epI
                 (DInterval.add (DInterval.mul sigP1 (ptDI m0Abs)) (DInterval.mul sigM1 (ptDI m1Abs)))).hi
               let rhsDefHi := SInt.add (SInt.sub (DInterval.mul (ptDI dcapHi) (ptDI hu3Hi)).hi cHpLo) errHpHi
               let a2Hp := DInterval.neg (DInterval.mul sigP1 qmI)
               let b2Hp := DInterval.mul sigM1 pmI
               some ⟨o0uHi, o1uHi, a0MaxPt, a1MaxPt, ⟨mu0Lo, mu0Hi⟩, ⟨mu1Lo, mu1Hi⟩,
                 pmI, qmI, epI, v1m2vI, a1Hp, b1Hp, rhsRhoHi, a2Hp, b2Hp, rhsDefHi⟩
           else
             some ⟨o0uHi, o1uHi, a0MaxPt, a1MaxPt, ⟨mu0Lo, mu0Hi⟩, ⟨mu1Lo, mu1Hi⟩,
               pmI, qmI, epI, v1m2vI, a1Hp, b1Hp, rhsRhoHi, DInterval.zero, DInterval.zero, SInt.zero⟩)
          none)
       none)
    none

/-- Evaluates `(rlLo, ruHi, ruCHi)` via LP dual multipliers (`eval_rho_bounds_from_dual_di`). -/
def evalRhoBoundsFromDual5To9DI
    (plI puI vI qlI quI s0lI s0uI s1lI s1uI hlPt huPt rcapI : DInterval)
    (hasDcap : Bool) (mh : MuHalfplanesDI)
    (lpRhoLo lpRhoHi : URat × URat) (rlCertU : URat) : Option (SInt × SInt × SInt) :=
  let hl3Lo := (DInterval.pow hlPt 3).lo
  let hu3Hi := (DInterval.pow huPt 3).hi
  cond (SInt.blt SInt.zero hl3Lo && SInt.ble hl3Lo hu3Hi &&
      mh.a0MaxPt.posGuard && mh.a1MaxPt.posGuard && rlCertU.valid)
    (Option.bind (evalRect2dDualHi5To9DI mh.mu0I mh.mu1I mh.a1Hp mh.b1Hp mh.rhsRhoHi
        hasDcap mh.a2Hp mh.b2Hp mh.rhsDefHi
        (DInterval.neg mh.qmI) mh.pmI mh.epI.hi true lpRhoHi.1 lpRhoHi.2) fun linRhoHi =>
     Option.bind (evalRect2dDualHi5To9DI mh.mu0I mh.mu1I mh.a1Hp mh.b1Hp mh.rhsRhoHi
        hasDcap mh.a2Hp mh.b2Hp mh.rhsDefHi
        mh.qmI (DInterval.neg mh.pmI) mh.epI.hi true lpRhoLo.1 lpRhoLo.2) fun negLinRhoLo =>
       let linRhoLo := SInt.negate negLinRhoLo
       let c0R := DInterval.sub (DInterval.mulNat 3 plI) mh.a0MaxPt
       let c1R := DInterval.sub (DInterval.mulNat 3 qlI) mh.a1MaxPt
       Option.bind (convexQuadMinLoDI (DInterval.invPos mh.a0MaxPt) c0R s0lI s0uI) fun q0Lo =>
       Option.bind (convexQuadMinLoDI (DInterval.invPos mh.a1MaxPt) c1R s1lI s1uI) fun q1Lo =>
         let g0Lo := mulNonnegIccLoDI qlI.lo quI.hi q0Lo
         let g1Lo := mulNonnegIccLoDI plI.lo puI.hi q1Lo
         let numRl1 := SInt.add mh.v1m2vI.lo (SInt.add g0Lo g1Lo)
         let numRl2 := SInt.add
           (SInt.add mh.v1m2vI.lo
             (DInterval.mulNat 3 (DInterval.mul (ptDI vI.lo) (DInterval.add s0lI s1lI))).lo)
           linRhoLo
         let rl1 := (divIccPosDI (ptDI numRl1) ⟨hl3Lo, hu3Hi⟩).lo
         let rl2 := (divIccPosDI (ptDI numRl2) ⟨hl3Lo, hu3Hi⟩).lo
         let rlBase := SInt.max (DInterval.ofNat 1).lo (SInt.max rl1 rl2)
         let rlLo :=
           if Nat.blt 0 rlCertU.num then
             let rlCI := DInterval.ofURat rlCertU
             match coupledTangentRhoExcessLo5To9DI plI puI vI qlI quI s0lI s0uI s1lI s1uI
                 mh.a0MaxPt mh.a1MaxPt rlCI with
             | some exRl => if SInt.ble SInt.zero exRl then SInt.max rlBase rlCI.lo else rlBase
             | none => rlBase
           else rlBase
         let numRu := SInt.add
           (SInt.add mh.v1m2vI.hi
             (DInterval.mulNat 3 (DInterval.mul (ptDI vI.hi) (DInterval.add s0uI s1uI))).hi)
           linRhoHi
         let ruHi := (divIccPosDI (ptDI numRu) (ptDI hl3Lo)).hi
         let ruCHi := SInt.min ruHi rcapI.hi
         forceHighSInt rlLo fun r1 =>
         forceHighSInt ruHi fun r2 =>
         forceHighSInt ruCHi fun r3 => some (r1, r2, r3))
    none

/-- Evaluates `(gI, gLoAbs, gHiAbs)` via LP dual multipliers (`eval_gamma_bounds_from_dual_di`). -/
def evalGammaBoundsFromDual5To9DI
    (plI puI vI s0lI s0uI s1lI s1uI hlPt huPt : DInterval)
    (ruCHi : SInt) (hasDcap : Bool) (mh : MuHalfplanesDI)
    (lpGamLo lpGamHi : URat × URat) : Option (DInterval × SInt × SInt) :=
  let hl3Lo := (DInterval.pow hlPt 3).lo
  let hu3Hi := (DInterval.pow huPt 3).hi
  cond (SInt.blt SInt.zero hl3Lo && SInt.ble hl3Lo hu3Hi)
    (let vpI := vp1m2pBounds5To9DI plI puI
     Option.bind (evalRect2dDualHi5To9DI mh.mu0I mh.mu1I mh.a1Hp mh.b1Hp mh.rhsRhoHi
        hasDcap mh.a2Hp mh.b2Hp mh.rhsDefHi
        mh.qmI mh.pmI mh.epI.hi false lpGamHi.1 lpGamHi.2) fun linGamHi =>
     Option.bind (evalRect2dDualHi5To9DI mh.mu0I mh.mu1I mh.a1Hp mh.b1Hp mh.rhsRhoHi
        hasDcap mh.a2Hp mh.b2Hp mh.rhsDefHi
        (DInterval.neg mh.qmI) (DInterval.neg mh.pmI) mh.epI.hi false lpGamLo.1 lpGamLo.2) fun negLinGamLo =>
       let linGamLo := SInt.negate negLinGamLo
       let gNumLo := SInt.add
         (SInt.add vpI.lo
           (DInterval.mulNat 3 (DInterval.sub (DInterval.mul (ptDI vI.lo) s1lI) (DInterval.mul (ptDI vI.hi) s0uI))).lo)
         linGamLo
       let gNumHi := SInt.add
         (SInt.add vpI.hi
           (DInterval.mulNat 3 (DInterval.sub (DInterval.mul (ptDI vI.hi) s1uI) (DInterval.mul (ptDI vI.lo) s0lI))).hi)
         linGamHi
       let gQI := divIccPosDI ⟨gNumLo, gNumHi⟩ ⟨hl3Lo, hu3Hi⟩
       let gl := SInt.max (SInt.negate ruCHi) gQI.lo
       let gu := SInt.min ruCHi gQI.hi
       let gLoAbs := if !gl.neg then gl else if gu.neg then SInt.negate gu else SInt.zero
       let gHiAbs := SInt.max ⟨false, gl.mag⟩ ⟨false, gu.mag⟩
       forceHighDI ⟨gl, gu⟩ fun gI =>
       forceHighSInt gLoAbs fun gLA =>
       forceHighSInt gHiAbs fun gHA => some (gI, gLA, gHA))
    none

/-- Certificate payload for a single `Rect2DTree` contraction step. -/
structure RectRefineSpec where
  tree : Rect2DTree
  na0L : URat
  na0U : URat
  na1L : URat
  na1U : URat
  ndlbU : URat
deriving Repr, DecidableEq

/-- Certificate payload for one iterative `(ρ, γ, R, a₀, a₁, D_cap)` refinement step. -/
structure RefineStepSpec where
  lpRlo : URat × URat
  lpRhi : URat × URat
  lpGlo : URat × URat
  lpGhi : URat × URat
  rlCertU : URat
  rectBefore : Option RectRefineSpec
  rectAfter : Option RectRefineSpec
deriving Repr, DecidableEq

/-- Running cell state during `verifyRefineSteps5To9DI`. -/
structure RefineState5To9 where
  plI : DInterval
  puI : DInterval
  vI : DInterval
  qlI : DInterval
  quI : DInterval
  s0lI : DInterval
  s0uI : DInterval
  s1lI : DInterval
  s1uI : DInterval
  hlPt : DInterval
  huPt : DInterval
  rcapI : DInterval
  a0MinU : URat
  a0MaxU : URat
  a1MinU : URat
  a1MaxU : URat
  rUrat : URat
  hasDcap : Bool
  dcapHi : SInt
  dLbU : URat
deriving Repr, DecidableEq

def RefineState5To9.force {β : Type} (st : RefineState5To9) (k : RefineState5To9 → β) : β :=
  forceHighDI st.plI fun plI =>
  forceHighDI st.puI fun puI =>
  forceHighDI st.vI fun vI =>
  forceHighDI st.qlI fun qlI =>
  forceHighDI st.quI fun quI =>
  forceHighDI st.s0lI fun s0lI =>
  forceHighDI st.s0uI fun s0uI =>
  forceHighDI st.s1lI fun s1lI =>
  forceHighDI st.s1uI fun s1uI =>
  forceHighDI st.hlPt fun hlPt =>
  forceHighDI st.huPt fun huPt =>
  forceHighDI st.rcapI fun rcapI =>
  forceURat5To9 st.a0MinU fun a0MinU =>
  forceURat5To9 st.a0MaxU fun a0MaxU =>
  forceURat5To9 st.a1MinU fun a1MinU =>
  forceURat5To9 st.a1MaxU fun a1MaxU =>
  forceURat5To9 st.rUrat fun rUrat =>
  forceBool5To9 st.hasDcap fun hasDcap =>
  forceHighSInt st.dcapHi fun dcapHi =>
  forceURat5To9 st.dLbU fun dLbU =>
    k ⟨plI, puI, vI, qlI, quI, s0lI, s0uI, s1lI, s1uI, hlPt, huPt, rcapI,
       a0MinU, a0MaxU, a1MinU, a1MaxU, rUrat, hasDcap, dcapHi, dLbU⟩

@[simp] theorem RefineState5To9.force_eq {β : Type} (st : RefineState5To9)
    (k : RefineState5To9 → β) : st.force k = k st := by
  rcases st with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  simp [RefineState5To9.force]

/-- Verifies a single `RefineStepSpec` transition. -/
def verifyOneRefineStep5To9DI (n : Nat) (st : RefineState5To9) (step : RefineStepSpec) :
    Option RefineState5To9 :=
  Option.bind (computeMuBoxAndHalfplanes5To9DI st.plI st.puI st.vI st.qlI st.quI
      st.s0lI st.s0uI st.s1lI st.s1uI st.huPt
      st.rUrat st.a0MinU st.a0MaxU st.a1MinU st.a1MaxU
      st.rcapI st.hasDcap st.dcapHi) fun mh =>
  Option.bind (evalRhoBoundsFromDual5To9DI st.plI st.puI st.vI st.qlI st.quI
      st.s0lI st.s0uI st.s1lI st.s1uI st.hlPt st.huPt st.rcapI
      st.hasDcap mh step.lpRlo step.lpRhi step.rlCertU) fun ⟨rlLo, _, ruCHi⟩ =>
  cond (!SInt.blt ruCHi rlLo)
    (Option.bind (evalGammaBoundsFromDual5To9DI st.plI st.puI st.vI
        st.s0lI st.s0uI st.s1lI st.s1uI st.hlPt st.huPt ruCHi
        st.hasDcap mh step.lpGlo step.lpGhi) fun ⟨gI, gLoAbs, gHiAbs⟩ =>
     Option.bind (selectRAndIhigh5To9DI n rlLo ruCHi gHiAbs) fun ⟨rNew, iHighHi⟩ =>
       let o0uNew := (DInterval.sub (DInterval.mul st.huPt (DInterval.ofURat rNew)) st.plI).hi
       let o1uNew := (DInterval.sub (DInterval.mul st.huPt (DInterval.ofURat rNew)) st.qlI).hi
       cond (!SInt.blt o0uNew SInt.zero && !SInt.blt o1uNew SInt.zero)
         (let afterBefore : Option (URat × URat × URat × URat × URat) :=
            match step.rectBefore with
            | none => some (st.a0MinU, st.a0MaxU, st.a1MinU, st.a1MaxU, st.dLbU)
            | some rb =>
              if checkRect2dTree5To9DI rb.tree st.plI st.puI st.vI st.qlI st.quI
                  st.s0lI st.s0uI st.s1lI st.s1uI o0uNew o1uNew st.rcapI st.hasDcap st.dcapHi
                  st.a0MinU st.a0MaxU st.a1MinU st.a1MaxU
                  rb.na0L rb.na0U rb.na1L rb.na1U rb.ndlbU then
                let d1 := if URat.ltVal st.dLbU rb.ndlbU then rb.ndlbU else st.dLbU
                some (rb.na0L, rb.na0U, rb.na1L, rb.na1U, d1)
              else none
          Option.bind afterBefore fun ⟨a0L1, a0U1, a1L1, a1U1, dLb1⟩ =>
          Option.bind (cellKFsF5To9DI n ruCHi rNew gLoAbs gHiAbs iHighHi) fun ⟨kfHi, sfHi, m4Hi⟩ =>
          Option.bind (betaBounds5To9DI st.plI st.puI st.vI st.qlI st.quI
              st.s0lI st.s0uI st.s1lI st.s1uI) fun bI =>
            let (hasD2, dcap2) :=
              match rawCapBoxWithJ5To9DI n rlLo ruCHi bI gI rNew kfHi sfHi m4Hi
                  (DInterval.ofURat dLb1).lo with
              | none => (st.hasDcap, st.dcapHi)
              | some cand =>
                if !cand.neg then
                  (true, if st.hasDcap then SInt.min st.dcapHi cand else cand)
                else (st.hasDcap, st.dcapHi)
            match step.rectAfter with
            | none =>
              some { st with
                a0MinU := a0L1, a0MaxU := a0U1, a1MinU := a1L1, a1MaxU := a1U1,
                rUrat := rNew, hasDcap := hasD2, dcapHi := dcap2, dLbU := dLb1 }
            | some ra =>
              if checkRect2dTree5To9DI ra.tree st.plI st.puI st.vI st.qlI st.quI
                  st.s0lI st.s0uI st.s1lI st.s1uI o0uNew o1uNew st.rcapI hasD2 dcap2
                  a0L1 a0U1 a1L1 a1U1 ra.na0L ra.na0U ra.na1L ra.na1U ra.ndlbU then
                let d2 := if URat.ltVal dLb1 ra.ndlbU then ra.ndlbU else dLb1
                some { st with
                  a0MinU := ra.na0L, a0MaxU := ra.na0U, a1MinU := ra.na1L, a1MaxU := ra.na1U,
                  rUrat := rNew, hasDcap := hasD2, dcapHi := dcap2, dLbU := d2 }
              else none)
         none)
    none

def verifyRefineStepsLoop5To9DI (n : Nat) (st : RefineState5To9) :
    List RefineStepSpec → Option RefineState5To9
  | [] => some st
  | s :: rest =>
    Option.bind (verifyOneRefineStep5To9DI n st s) fun st' =>
      st'.force fun stF =>
      verifyRefineStepsLoop5To9DI n stF rest

/-- Reduced `(1 - pl)` rational (`pl ≤ 1`). -/
def uratOneSubReduced (plU : URat) : URat :=
  let num := Nat.sub plU.den plU.num
  let den := plU.den
  let g := Nat.gcd num den
  if Nat.beq g 0 then ⟨0, 1⟩ else ⟨Nat.div num g, Nat.div den g⟩

/-- Initializes `RefineState5To9` on `box` and runs `steps`. -/
def verifyRefineSteps5To9DI (n : Nat) (plU puU s0lU s0uU s1lU s1uU rcapU : URat)
    (steps : List RefineStepSpec) : Option RefineState5To9 :=
  cond (plU.valid && puU.valid && s0lU.valid && s0uU.valid && s1lU.valid && s1uU.valid &&
      rcapU.valid && URat.leVal plU puU && URat.leVal puU ⟨1, 1⟩ &&
      URat.leVal s0lU s0uU && URat.leVal s1lU s1uU)
    (let plI := DInterval.ofURat plU
     let puI := DInterval.ofURat puU
     let s0lI := DInterval.ofURat s0lU
     let s0uI := DInterval.ofURat s0uU
     let s1lI := DInterval.ofURat s1lU
     let s1uI := DInterval.ofURat s1uU
     let rcapI := DInterval.ofURat rcapU
     let (vI, qlI, quI) := vBounds5To9DI plU puU plI puI
     cond (plI.posGuard && qlI.posGuard && vI.posGuard)
       (let slI := DInterval.add (DInterval.mul qlI s0lI) (DInterval.mul plI s1lI)
        let suI := DInterval.add (DInterval.mul quI s0uI) (DInterval.mul puI s1uI)
        let h2Lo := SInt.add vI.lo slI.lo
        let h2Hi := SInt.add vI.hi suI.hi
        cond (SInt.blt SInt.zero h2Lo && SInt.ble h2Lo h2Hi)
          (Option.bind (sqrtCheckedFast5To9 (ptDI h2Lo)) fun sqLo =>
           Option.bind (sqrtCheckedFast5To9 (ptDI h2Hi)) fun sqHi =>
             let hlPt := ptDI sqLo.lo
             let huPt := ptDI sqHi.hi
             cond hlPt.posGuard
               (let qMaxU := uratOneSubReduced plU
                let rInit : URat := if Nat.beq n 5 then ⟨99, 40⟩ else ⟨5, 2⟩
                let st0 : RefineState5To9 :=
                  ⟨plI, puI, vI, qlI, quI, s0lI, s0uI, s1lI, s1uI, hlPt, huPt, rcapI,
                   ⟨0, 1⟩, puU, ⟨0, 1⟩, qMaxU, rInit, false, SInt.zero, ⟨0, 1⟩⟩
                st0.force fun st0F => verifyRefineStepsLoop5To9DI n st0F steps)
               none)
          none)
       none)
    none

/-! ## 6. 16-Vertex Cell Precomputation (`CellCountPrecompDI`) & Candidate Evaluators -/

def mgf1Ts5To9 : List URat := [⟨11, 20⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨7, 2⟩, ⟨11, 2⟩]
def mgf2Ts5To9 : List URat := [⟨1, 1⟩, ⟨2, 1⟩, ⟨7, 2⟩]
def qcRmults5To9 : List URat := [⟨13, 20⟩, ⟨17, 20⟩, ⟨21, 20⟩]
def out1OfKBws5To9 : List URat := [⟨1, 20⟩, ⟨3, 25⟩, ⟨1, 4⟩, ⟨9, 20⟩]
def out2OfKBws5To9 : List URat := [⟨1, 10⟩, ⟨11, 50⟩]
def outQuarticAqs5To9 : List URat := [⟨9, 50⟩, ⟨3, 10⟩, ⟨23, 50⟩, ⟨7, 10⟩, ⟨11, 10⟩, ⟨17, 10⟩]

/-- Binomial term `C(n, j) p^j (1 - p)^(n - j)` on `pI`. -/
def binomTerm5To9DI (n : Nat) (pI : DInterval) (j : Nat) : DInterval :=
  forceHighNat (Nat.choose n j) fun c =>
    let qI := DInterval.sub (DInterval.ofNat 1) pI
    DInterval.mulNat c (DInterval.mul (DInterval.pow pI j) (DInterval.pow qI (Nat.sub n j)))

/-- Exact PMF enclosure over `p ∈ [pl, pu]` (`binomial_term_ge_min_endpoints` + `binomial_term_le_mode_or_endpoints`). -/
def binomPmfBounds5To9DI (n : Nat) (plU puU : URat) (plI puI : DInterval) (j : Nat) : DInterval :=
  if Nat.beq n 0 then DInterval.ofNat 1
  else
    let vL := binomTerm5To9DI n plI j
    let vU := binomTerm5To9DI n puI j
    let lo := SInt.min vL.lo vU.lo
    let hi0 := SInt.max vL.hi vU.hi
    let hi :=
      if Nat.ble (Nat.mul plU.num n) (Nat.mul j plU.den) &&
          Nat.ble (Nat.mul j puU.den) (Nat.mul puU.num n) then
        let vM := binomTerm5To9DI n (DInterval.ofURat ⟨j, n⟩) j
        SInt.max hi0 vM.hi
      else hi0
    ⟨lo, hi⟩

def binomCdfHiLoopDI (n : Nat) (pI : DInterval) : Nat → Nat → SInt → SInt
  | 0, _, acc => acc
  | rem + 1, j, acc =>
    let acc' := SInt.add acc (binomTerm5To9DI n pI j).hi
    binomCdfHiLoopDI n pI rem (Nat.add j 1) acc'

/-- Upper bound `SInt` on `∑_{j=0}^k C(n, j) p^j (1 - p)^(n - j)` (`1` if `k ≥ n`). -/
def binomCdfHi5To9DI (n : Nat) (pI : DInterval) (k : Nat) : SInt :=
  if Nat.ble n k then (DInterval.ofNat 1).hi
  else binomCdfHiLoopDI n pI (Nat.add k 1) 0 SInt.zero

/-- Enclosures `(oneSidedMgfM B t w, max 0 (oneSidedMgfMDeriv B t w))`. -/
def oneSidedMgfValDeriv5To9DI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (wI bI : DInterval) (tU : URat) : Option (DInterval × DInterval) :=
  if !bI.posGuard then some (DInterval.ofNat 1, DInterval.zero)
  else
    let tI := DInterval.ofURat tU
    let tbI := DInterval.mul tI bI
    Option.bind (expNonnegIvalFastDI tTree node512 tbI) fun etbI =>
      let twDivB := DInterval.divPos (DInterval.mul tI wI) bI
      Option.bind (expNegIvalFastDI tTree node512 twDivB) fun emI =>
        let b2 := DInterval.sq bI
        let denom := DInterval.add b2 wI
        let denom2 := DInterval.sq denom
        cond (denom.posGuard && denom2.posGuard)
          (let valNum := DInterval.add (DInterval.mul b2 emI) (DInterval.mul wI etbI)
           let valI := DInterval.divPos valNum denom
           let fac1 := DInterval.divPos b2 denom2
           let oneP := DInterval.add (DInterval.ofNat 1) (DInterval.divPos (DInterval.mul tI denom) bI)
           let derivInner := diMaxZero5To9 (DInterval.sub etbI (DInterval.mul oneP emI))
           let derivI := DInterval.mul fac1 derivInner
           forceHighDI valI fun v' =>
           forceHighDI derivI fun d' => some (v', d'))
          none

/-- Enclosures `(c2, c3)` for `prob_commonNoiseSum_le_chernoff_cubic_secant`. -/
def cubicSecantQ5To9DI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (aI bI : DInterval) (tU : URat) : Option (DInterval × DInterval) :=
  let spanI := DInterval.sub bI aI
  cond (spanI.posGuard && SInt.ble spanI.lo spanI.hi)
    (let tI := DInterval.ofURat tU
     let t2I := DInterval.sq tI
     Option.bind (expQuadRemIvalFastDI tTree node512 (DInterval.mul tI aI)) fun paI =>
     Option.bind (expQuadRemIvalFastDI tTree node512 (DInterval.mul tI bI)) fun pbI =>
       let numC2 := DInterval.sub (DInterval.mul bI paI) (DInterval.mul aI pbI)
       let c2I := divIccPosDI (DInterval.mul t2I numC2) spanI
       let numC3 := DInterval.sub pbI paI
       let c3I := divIccPosDI (DInterval.mul t2I numC3) spanI
       forceHighDI c2I fun r2 =>
       forceHighDI c3I fun r3 => some (r2, r3))
    none

/-- Enclosures `(B_I, c2_I, c0_I)` for `prob_commonNoiseSum_le_quasiconcave_cubic`. -/
def quasiconcaveCubicCoeffs5To9DI (rI dI bigRI : DInterval) :
    Option (DInterval × DInterval × DInterval) :=
  let dmr := DInterval.sub dI rI
  let rmr := DInterval.sub bigRI rI
  let rmd := DInterval.sub bigRI dI
  let dmr2 := DInterval.sq dmr
  let rmr2 := DInterval.sq rmr
  cond (dmr.posGuard && rmr.posGuard && rmd.posGuard && SInt.ble rmd.lo rmd.hi &&
      dmr2.posGuard && rmr2.posGuard)
    (let invD := DInterval.invPos dmr2
     let invR := DInterval.invPos rmr2
     let bI := divIccPosDI (DInterval.sub invD invR) rmd
     let aI := DInterval.add invD (DInterval.mul bI dI)
     let c2I := DInterval.add aI (DInterval.mulNat 2 (DInterval.mul bI rI))
     let c0I := DInterval.mul aI (DInterval.sq rI)
     forceHighDI bI fun b' =>
     forceHighDI c2I fun c2' =>
     forceHighDI c0I fun c0' => some (b', c2', c0'))
    none

/-- Lower bound `SInt` on `concaveF2 q` for `q ≤ qHi`. -/
def concaveF2Lo5To9DI (qHi : SInt) : SInt :=
  let t := ptDI (SInt.maxZero qHi)
  if SInt.ble t.hi (DInterval.ofURat ⟨1, 2⟩).lo then
    let t2 := DInterval.sq t
    let t3 := DInterval.mul t2 t
    (DInterval.add (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 3 t2)) (DInterval.mulNat 2 t3)).lo
  else
    (DInterval.sub (DInterval.ofURat ⟨5, 4⟩) (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) t)).lo

/-- A 4D vertex `(s₀, s₁, μ₀, μ₁)` of `T₀ × T₁`. -/
structure Vert4D where
  s0 : DInterval
  s1 : DInterval
  m0 : DInterval
  m1 : DInterval
deriving Repr, DecidableEq

def Vert4D.force {β : Type} (v : Vert4D) (k : Vert4D → β) : β :=
  forceHighDI v.s0 fun s0 =>
  forceHighDI v.s1 fun s1 =>
  forceHighDI v.m0 fun m0 =>
  forceHighDI v.m1 fun m1 =>
    k ⟨s0, s1, m0, m1⟩

@[simp] theorem Vert4D.force_eq {β : Type} (v : Vert4D) (k : Vert4D → β) :
    v.force k = k v := by
  rcases v with ⟨_, _, _, _⟩
  simp [Vert4D.force]

def Quad4.forceVert4D {β : Type} (q : Quad4 Vert4D) (k : Quad4 Vert4D → β) : β :=
  q.v0.force fun v0 =>
  q.v1.force fun v1 =>
  q.v2.force fun v2 =>
  q.v3.force fun v3 =>
    k ⟨v0, v1, v2, v3⟩

@[simp] theorem Quad4.forceVert4D_eq {β : Type} (q : Quad4 Vert4D) (k : Quad4 Vert4D → β) :
    Quad4.forceVert4D q k = k q := by
  rcases q with ⟨_, _, _, _⟩
  simp [Quad4.forceVert4D]

def Grid16.forceVert4D {β : Type} (g : Grid16 Vert4D) (k : Grid16 Vert4D → β) : β :=
  Quad4.forceVert4D g.v0 fun r0 =>
  Quad4.forceVert4D g.v1 fun r1 =>
  Quad4.forceVert4D g.v2 fun r2 =>
  Quad4.forceVert4D g.v3 fun r3 =>
    k ⟨r0, r1, r2, r3⟩

@[simp] theorem Grid16.forceVert4D_eq {β : Type} (g : Grid16 Vert4D) (k : Grid16 Vert4D → β) :
    Grid16.forceVert4D g k = k g := by
  rcases g with ⟨_, _, _, _⟩
  simp [Grid16.forceVert4D]

def forceMgfEntry5To9 {β : Type} (e : Option (URat × List (Option (Grid16 SInt))))
    (k : Option (URat × List (Option (Grid16 SInt))) → β) : β :=
  forceOpt5To9
    (fun (tU, byJ) f =>
      forceURat5To9 tU fun tU' =>
      forceList5To9 (fun o g => forceOpt5To9 (fun gr h => Grid16.forceSInt gr h) o g) byJ fun byJ' =>
        f (tU', byJ'))
    e k

@[simp] theorem forceMgfEntry5To9_eq {β : Type} (e : Option (URat × List (Option (Grid16 SInt))))
    (k : Option (URat × List (Option (Grid16 SInt))) → β) :
    forceMgfEntry5To9 e k = k e := by
  apply forceOpt5To9_eq _ e k
  intro γ p f
  rcases p with ⟨tU, byJ⟩
  simp only [forceURat5To9_eq]
  rw [forceList5To9_eq (fun o g => forceOpt5To9_eq (fun gr h => Grid16.forceSInt_eq gr h) o g)]

/-- Precomputed 16-vertex cell data shared across all `(k, u)` leaves in a `PASS` cell. -/
structure CellCountPrecompDI where
  n : Nat
  plU : URat
  puU : URat
  plI : DInterval
  puI : DInterval
  pmI : DInterval
  qmI : DInterval
  epI : DInterval
  vI : DInterval
  qlI : DInterval
  quI : DInterval
  s0lI : DInterval
  s0uI : DInterval
  s0mI : DInterval
  s1lI : DInterval
  s1uI : DInterval
  s1mI : DInterval
  hlPt : DInterval
  huPt : DInterval
  o0lLo : SInt
  o0uHi : SInt
  o1lLo : SInt
  o1uHi : SInt
  a0MinI : DInterval
  a0MaxPt : DInterval
  a1MinI : DInterval
  a1MaxPt : DInterval
  verts : Grid16 Vert4D
  rVertsLo : Grid16 SInt
  rConstLo : SInt
  useR4dOk : Bool
  hRhoLo : Grid16 SInt
  hDefLo : Grid16 SInt
  useDef : Bool
  bPmf : List DInterval
  sqnI : DInterval
  rayNegOk : Bool
  rayPosOk : Bool
  vjVerts : List (Grid16 DInterval)
  vjM : List DInterval
  vjHi : List SInt
  m3Verts : List (Grid16 DInterval)
  m4VertsHi : List (Grid16 SInt)
  mgf1Table : List (Option (URat × List (Option (Grid16 SInt))))
  mgf2Table : List (Option (URat × List (Option (Grid16 SInt))))
deriving Repr

def CellCountPrecompDI.force {β : Type} (pre : CellCountPrecompDI)
    (k : CellCountPrecompDI → β) : β :=
  forceHighNat pre.n fun n =>
  forceURat5To9 pre.plU fun plU =>
  forceURat5To9 pre.puU fun puU =>
  forceHighDI pre.plI fun plI =>
  forceHighDI pre.puI fun puI =>
  forceHighDI pre.pmI fun pmI =>
  forceHighDI pre.qmI fun qmI =>
  forceHighDI pre.epI fun epI =>
  forceHighDI pre.vI fun vI =>
  forceHighDI pre.qlI fun qlI =>
  forceHighDI pre.quI fun quI =>
  forceHighDI pre.s0lI fun s0lI =>
  forceHighDI pre.s0uI fun s0uI =>
  forceHighDI pre.s0mI fun s0mI =>
  forceHighDI pre.s1lI fun s1lI =>
  forceHighDI pre.s1uI fun s1uI =>
  forceHighDI pre.s1mI fun s1mI =>
  forceHighDI pre.hlPt fun hlPt =>
  forceHighDI pre.huPt fun huPt =>
  forceHighSInt pre.o0lLo fun o0lLo =>
  forceHighSInt pre.o0uHi fun o0uHi =>
  forceHighSInt pre.o1lLo fun o1lLo =>
  forceHighSInt pre.o1uHi fun o1uHi =>
  forceHighDI pre.a0MinI fun a0MinI =>
  forceHighDI pre.a0MaxPt fun a0MaxPt =>
  forceHighDI pre.a1MinI fun a1MinI =>
  forceHighDI pre.a1MaxPt fun a1MaxPt =>
  Grid16.forceVert4D pre.verts fun verts =>
  Grid16.forceSInt pre.rVertsLo fun rVertsLo =>
  forceHighSInt pre.rConstLo fun rConstLo =>
  forceBool5To9 pre.useR4dOk fun useR4dOk =>
  Grid16.forceSInt pre.hRhoLo fun hRhoLo =>
  Grid16.forceSInt pre.hDefLo fun hDefLo =>
  forceBool5To9 pre.useDef fun useDef =>
  forceList5To9 (fun d f => forceHighDI d f) pre.bPmf fun bPmf =>
  forceHighDI pre.sqnI fun sqnI =>
  forceBool5To9 pre.rayNegOk fun rayNegOk =>
  forceBool5To9 pre.rayPosOk fun rayPosOk =>
  forceList5To9 (fun g f => Grid16.forceDI g f) pre.vjVerts fun vjVerts =>
  forceList5To9 (fun d f => forceHighDI d f) pre.vjM fun vjM =>
  forceList5To9 (fun s f => forceHighSInt s f) pre.vjHi fun vjHi =>
  forceList5To9 (fun g f => Grid16.forceDI g f) pre.m3Verts fun m3Verts =>
  forceList5To9 (fun g f => Grid16.forceSInt g f) pre.m4VertsHi fun m4VertsHi =>
  forceList5To9 (fun e f => forceMgfEntry5To9 e f) pre.mgf1Table fun mgf1Table =>
  forceList5To9 (fun e f => forceMgfEntry5To9 e f) pre.mgf2Table fun mgf2Table =>
    k ⟨n, plU, puU, plI, puI, pmI, qmI, epI, vI, qlI, quI,
       s0lI, s0uI, s0mI, s1lI, s1uI, s1mI, hlPt, huPt,
       o0lLo, o0uHi, o1lLo, o1uHi, a0MinI, a0MaxPt, a1MinI, a1MaxPt,
       verts, rVertsLo, rConstLo, useR4dOk, hRhoLo, hDefLo, useDef,
       bPmf, sqnI, rayNegOk, rayPosOk, vjVerts, vjM, vjHi,
       m3Verts, m4VertsHi, mgf1Table, mgf2Table⟩

@[simp] theorem CellCountPrecompDI.force_eq {β : Type} (pre : CellCountPrecompDI)
    (k : CellCountPrecompDI → β) : pre.force k = k pre := by
  rcases pre with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  simp [CellCountPrecompDI.force]

/-- Builds the 16 trapezoid vertices `T₀ × T₁` (`s0m_trap := 0` when `s0l = 0`). -/
def buildTrapezoid16VertsDI (s0lU s1lU : URat)
    (s0lI s0uI s0mI s1lI s1uI s1mI o0uPt o1uPt a0MaxPt a1MaxPt : DInterval) :
    Grid16 Vert4D :=
  let (mL0, bL0, mU0, bU0) :=
    if Nat.beq s0lU.num 0 then
      (DInterval.neg o0uPt, DInterval.zero, a0MaxPt, DInterval.zero)
    else
      let ml := if SInt.blt SInt.zero o0uPt.lo then
        DInterval.sub (DInterval.divPos (DInterval.mulNat 2 s0mI) o0uPt) o0uPt else DInterval.zero
      let bl := if SInt.blt SInt.zero o0uPt.lo then
        DInterval.neg (DInterval.divPos (DInterval.sq s0mI) o0uPt) else DInterval.zero
      let mu := if a0MaxPt.posGuard then
        DInterval.sub a0MaxPt (DInterval.divPos (DInterval.mulNat 2 s0mI) a0MaxPt) else DInterval.zero
      let bu := if a0MaxPt.posGuard then
        DInterval.divPos (DInterval.sq s0mI) a0MaxPt else DInterval.zero
      (ml, bl, mu, bu)
  let (mL1, bL1, mU1, bU1) :=
    if Nat.beq s1lU.num 0 then
      (DInterval.neg a1MaxPt, DInterval.zero, o1uPt, DInterval.zero)
    else
      let ml := if a1MaxPt.posGuard then
        DInterval.add (DInterval.neg a1MaxPt) (DInterval.divPos (DInterval.mulNat 2 s1mI) a1MaxPt)
        else DInterval.zero
      let bl := if a1MaxPt.posGuard then
        DInterval.neg (DInterval.divPos (DInterval.sq s1mI) a1MaxPt) else DInterval.zero
      let mu := if SInt.blt SInt.zero o1uPt.lo then
        DInterval.sub o1uPt (DInterval.divPos (DInterval.mulNat 2 s1mI) o1uPt) else DInterval.zero
      let bu := if SInt.blt SInt.zero o1uPt.lo then
        DInterval.divPos (DInterval.sq s1mI) o1uPt else DInterval.zero
      (ml, bl, mu, bu)
  let t0 : Quad4 (DInterval × DInterval) :=
    ⟨(s0lI, DInterval.add (DInterval.mul mL0 s0lI) bL0),
     (s0lI, DInterval.add (DInterval.mul mU0 s0lI) bU0),
     (s0uI, DInterval.add (DInterval.mul mL0 s0uI) bL0),
     (s0uI, DInterval.add (DInterval.mul mU0 s0uI) bU0)⟩
  let t1 : Quad4 (DInterval × DInterval) :=
    ⟨(s1lI, DInterval.add (DInterval.mul mL1 s1lI) bL1),
     (s1lI, DInterval.add (DInterval.mul mU1 s1lI) bU1),
     (s1uI, DInterval.add (DInterval.mul mL1 s1uI) bL1),
     (s1uI, DInterval.add (DInterval.mul mU1 s1uI) bU1)⟩
  Grid16.product (fun p0 p1 => ⟨p0.1, p1.1, p0.2, p1.2⟩) t0 t1

/-- Builds `rVertsLo` (`rho_ge_r_conc_and_concave`). -/
def buildRVertsLoDI (verts : Grid16 Vert4D)
    (pmI qmI epI vlPt vuPt quI puI huPt : DInterval) (hl3Lo hu3Hi : SInt) :
    Option (Grid16 SInt) :=
  Option.bind (sqrtCheckedFast5To9 vuPt) fun sqVu =>
  cond sqVu.posGuard
    (let r0BernLo := SInt.maxZero
       (DInterval.divPos (diMaxZero5To9 (DInterval.sub (DInterval.ofNat 1) (DInterval.mulNat 2 vuPt))) sqVu).lo
     let r0Pt := ptDI r0BernLo
     let evalV := fun (v : Vert4D) =>
       let linM := DInterval.sub
         (DInterval.add (DInterval.mul (DInterval.neg qmI) v.m0) (DInterval.mul pmI v.m1))
         (DInterval.mul epI (diAbs5To9 (DInterval.add v.m0 v.m1)))
       let penR0 := DInterval.mul (DInterval.mul (DInterval.ofURat ⟨3, 2⟩) (DInterval.mul r0Pt huPt))
         (DInterval.add (DInterval.mul quI v.s0) (DInterval.mul puI v.s1))
       let nI := DInterval.sub (DInterval.add (DInterval.mulNat 3 (DInterval.mul vlPt (DInterval.add v.s0 v.s1))) linM) penR0
       let qN := (divIccPosDI (ptDI nI.lo) ⟨hl3Lo, hu3Hi⟩).lo
       SInt.add r0BernLo qN
     Grid16.forceSInt (Grid16.map evalV verts) fun g => some g)
    none

/-- Builds `(hRhoLo, hDefLo)` across all 16 vertices. -/
def buildHRhoAndDef16DI (verts : Grid16 Vert4D)
    (plI puI vI qlI quI s0lI s0uI s1lI s1uI a0MinI a0MaxPt a1MinI a1MaxPt : DInterval)
    (pmI qmI epI vlPt vuPt v1m2vI rcapI : DInterval)
    (useDef : Bool) (dcapHi : SInt) : Option (Grid16 SInt × Grid16 SInt) :=
  let bdefOk : Bool :=
    if useDef then
      (defectRectLbAndHpConstLo5To9DI plI puI vI qlI quI s0lI s0uI s1lI s1uI
        a0MinI a0MaxPt a1MinI a1MaxPt).isSome
    else true
  cond bdefOk
    (let bSigLo := bernoulliDefectSqLb5To9DI plI puI
     let fLo := inwardConcaveMinLo5To9DI a0MinI a0MaxPt a1MinI a1MaxPt
     let b0DefLo := SInt.add bSigLo (DInterval.mulNat 6 (ptDI (mulNonnegIccLoDI vI.lo vI.hi fLo))).lo
     let sigP3 := DInterval.add sigmaLo5To9I (DInterval.ofNat 3)
     let sigP1 := DInterval.add sigmaLo5To9I (DInterval.ofNat 1)
     let sigM1 := DInterval.sub sigmaLo5To9I (DInterval.ofNat 1)
     let rawC0Lo := (DInterval.sub (DInterval.mul (DInterval.mulNat 3 plI) sigP3) (DInterval.mulNat 6 a0MaxPt)).lo
     let cs0DefLo := mulNonnegIccLoDI qlI.lo quI.hi rawC0Lo
     let rawC1Lo := (DInterval.sub (DInterval.mul (DInterval.mulNat 3 qlI) sigP1) (DInterval.mulNat 6 a1MaxPt)).lo
     let cs1DefLo := mulNonnegIccLoDI plI.lo puI.hi rawC1Lo
     let evalOne := fun (v : Vert4D) =>
       let xUpHi := (DInterval.add (DInterval.add vuPt (DInterval.mul quI v.s0)) (DInterval.mul puI v.s1)).hi
       match rpow32HiCheckedDI xUpHi with
       | none => (SInt.zero, SInt.zero)
       | some h3UpHi =>
         let hrPos := (DInterval.add
           (DInterval.add (ptDI v1m2vI.lo) (DInterval.mulNat 3 (DInterval.mul vlPt (DInterval.add v.s0 v.s1))))
           (DInterval.sub (DInterval.mul (DInterval.neg qmI) v.m0) (DInterval.neg (DInterval.mul pmI v.m1)))).lo
         let hrNeg := SInt.add
           (DInterval.mul epI (diAbs5To9 (DInterval.add v.m0 v.m1))).hi
           (DInterval.mul rcapI (ptDI h3UpHi)).hi
         let hr := SInt.sub hrPos hrNeg
         let hd :=
           if useDef then
             let hdLin := (DInterval.add
               (DInterval.add (ptDI b0DefLo)
                 (DInterval.add (DInterval.mul (ptDI cs0DefLo) v.s0) (DInterval.mul (ptDI cs1DefLo) v.s1)))
               (DInterval.add (DInterval.mul (DInterval.neg (DInterval.mul sigP1 qmI)) v.m0)
                 (DInterval.mul (DInterval.mul sigM1 pmI) v.m1))).lo
             let hdAbs := (DInterval.mul epI
               (DInterval.add (DInterval.mul sigP1 (diAbs5To9 v.m0)) (DInterval.mul sigM1 (diAbs5To9 v.m1)))).hi
             let hdCap := (DInterval.mul (ptDI dcapHi) (ptDI h3UpHi)).hi
             SInt.sub (SInt.sub hdLin hdAbs) hdCap
           else SInt.zero
         (hr, hd)
     -- Also check `rpow32HiCheckedDI` succeeded on all 16 vertices:
     let allOk := Grid16.all (fun v =>
       (rpow32HiCheckedDI (DInterval.add (DInterval.add vuPt (DInterval.mul quI v.s0)) (DInterval.mul puI v.s1)).hi).isSome) verts
     cond allOk
       (let pairs := Grid16.map evalOne verts
        Grid16.forceSInt (Grid16.map Prod.fst pairs) fun hrG =>
        Grid16.forceSInt (Grid16.map Prod.snd pairs) fun hdG => some (hrG, hdG))
       none)
    none

def outerRayNegLoopDI (n : Nat) (s0uI s1uI : DInterval) (bPmf : List DInterval) :
    Nat → Nat → SInt → Option SInt
  | 0, _, acc => some acc
  | rem + 1, j, acc =>
    Option.bind (listGetOpt bPmf j) fun bjI =>
      let vjHi := DInterval.add (DInterval.mulNat (Nat.sub n j) s0uI) (DInterval.mulNat j s1uI)
      let dj2 := DInterval.sq (DInterval.add (DInterval.ofNat j) (DInterval.ofURat ⟨1, 2⟩))
      let denJ := DInterval.add vjHi dj2
      cond denJ.posGuard
        (let term := (DInterval.mul (ptDI bjI.hi) (DInterval.divPos vjHi denJ)).hi
         outerRayNegLoopDI n s0uI s1uI bPmf rem (Nat.add j 1) (SInt.add acc term))
        none

/-- Checks both outer threshold rays (`outer_ray_neg_score_lt` and `outer_ray_pos_score_lt`). -/
def checkOuterRays5To9DI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (n : Nat) (puI s0uI s1uI huPt sqnHiPt : DInterval) (rConstLo : SInt) (bPmf : List DInterval) :
    Option (Bool × Bool) :=
  let rConstPt := ptDI rConstLo
  let denPos := DInterval.mul sqnHiPt huPt
  cond (rConstPt.posGuard && denPos.posGuard && SInt.ble denPos.lo denPos.hi)
    (Option.bind (outerRayNegLoopDI n s0uI s1uI bPmf (Nat.add n 1) 0 SInt.zero) fun zNegHi =>
       let rayNegHi := (DInterval.mul (DInterval.divPos sqnHiPt rConstPt) (ptDI zNegHi)).hi
       let rayNegOk := SInt.blt rayNegHi target4097Lo
       let numPos := DInterval.sub (DInterval.add (DInterval.ofNat n) (DInterval.ofURat ⟨1, 2⟩))
         (DInterval.mulNat n puI)
       let argPosLo := (divIccPosDI numPos denPos).lo
       let cdfPosLo := gaussCDFLoFastDI tTree node512 argPosLo
       let oneMCdfHi := (DInterval.sub (DInterval.ofNat 1) (ptDI cdfPosLo)).hi
       let rayPosHi := (DInterval.mul (DInterval.divPos sqnHiPt rConstPt) (ptDI oneMCdfHi)).hi
       let rayPosOk := SInt.blt rayPosHi target4097Lo
       some (rayNegOk, rayPosOk))
    none

/-- Precomputes 4th-moment vertex upper bounds `m4VertsHi` for `ke = 0..n`. -/
def buildM4VertsHiListDI (n : Nat) (verts : Grid16 Vert4D)
    (a0MinI a0MaxPt a1MinI a1MaxPt : DInterval) (o0lLo o0uHi o1lLo o1uHi : SInt) :
    List (Grid16 SInt) :=
  let o0uPt := ptDI o0uHi
  let o1uPt := ptDI o1uHi
  let c4_0a := DInterval.sub a0MaxPt (ptDI o0lLo)
  let c4_0b := DInterval.sub (ptDI a0MinI.lo) o0uPt
  let c4_1a := DInterval.sub o1uPt (ptDI a1MinI.lo)
  let c4_1b := DInterval.sub (ptDI o1lLo) a1MaxPt
  let o0a0 := DInterval.mul o0uPt a0MaxPt
  let o1a1 := DInterval.mul o1uPt a1MaxPt
  buildList0ToN (fun ke =>
    let nk := Nat.sub n ke
    let nkPair := if Nat.ble 1 nk then Nat.mul nk (Nat.sub nk 1) else 0
    let kePair := if Nat.ble 1 ke then Nat.mul ke (Nat.sub ke 1) else 0
    let crossCoef := Nat.mul 2 (Nat.mul nk ke)
    let g := Grid16.map (fun v =>
      let cm0Hi := SInt.max (DInterval.mul c4_0a v.m0).hi (DInterval.mul c4_0b v.m0).hi
      let cm1Hi := SInt.max (DInterval.mul c4_1a v.m1).hi (DInterval.mul c4_1b v.m1).hi
      let t0Hi := SInt.maxZero (SInt.add cm0Hi (DInterval.mul o0a0 v.s0).hi)
      let t1Hi := SInt.maxZero (SInt.add cm1Hi (DInterval.mul o1a1 v.s1).hi)
      let crossHi := (DInterval.add
        (DInterval.add (DInterval.mulNat nkPair (DInterval.sq v.s0))
          (DInterval.mulNat crossCoef (DInterval.mul v.s0 v.s1)))
        (DInterval.mulNat kePair (DInterval.sq v.s1))).hi
      (DInterval.add
        (DInterval.add (DInterval.mulNat nk (ptDI t0Hi)) (DInterval.mulNat ke (ptDI t1Hi)))
        (DInterval.mulNat 3 (ptDI crossHi))).hi) verts
    Grid16.forceSInt g id) n

/-- Precomputes one-sided MGF factor vectors (`codes 7..11`). -/
def buildMgf1TableDI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (n : Nat) (verts : Grid16 Vert4D) (s0mI s1mI o0uPt a1MaxPt : DInterval) :
    List (Option (URat × List (Option (Grid16 SInt)))) :=
  mgf1Ts5To9.map fun tU =>
    match oneSidedMgfValDeriv5To9DI tTree node512 s0mI o0uPt tU,
          oneSidedMgfValDeriv5To9DI tTree node512 s1mI a1MaxPt tU with
    | some (m0I, dm0I), some (m1I, dm1I) =>
      let p0S := SInt.max (DInterval.ofURat ⟨1, 1000000⟩).hi m0I.hi
      let p1S := SInt.max (DInterval.ofURat ⟨1, 1000000⟩).hi m1I.hi
      let p0Pt := ptDI p0S
      let p1Pt := ptDI p1S
      if p0Pt.posGuard && p1Pt.posGuard then
        let q0V := Grid16.map (fun v =>
          (DInterval.divPos (diMaxZero5To9 (DInterval.add m0I (DInterval.mul dm0I (DInterval.sub v.s0 s0mI)))) p0Pt).hi) verts
        let q1V := Grid16.map (fun v =>
          (DInterval.divPos (diMaxZero5To9 (DInterval.add m1I (DInterval.mul dm1I (DInterval.sub v.s1 s1mI)))) p1Pt).hi) verts
        let byJ := buildList0ToN (fun j =>
          if Nat.beq j 0 then none
          else
            let w0I := DInterval.ofURat ⟨Nat.sub n j, n⟩
            let w1I := DInterval.ofURat ⟨j, n⟩
            let pProdPt := ptDI (DInterval.mul (DInterval.pow p0Pt (Nat.sub n j)) (DInterval.pow p1Pt j)).hi
            let gj := Grid16.zipWith (fun q0 q1 =>
              (DInterval.mul pProdPt
                (DInterval.pow (DInterval.add (DInterval.mul w0I (ptDI q0)) (DInterval.mul w1I (ptDI q1))) n)).hi) q0V q1V
            Grid16.forceSInt gj fun g' => some g') n
        some (tU, byJ)
      else none
    | _, _ => none

/-- Precomputes cubic-secant MGF factor vectors (`codes 12..14`). -/
def buildMgf2TableDI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (n : Nat) (verts : Grid16 Vert4D) (s0mI s1mI o0uPt o1uPt a0MaxPt a1MaxPt : DInterval) :
    List (Option (URat × List (Option (Grid16 SInt)))) :=
  mgf2Ts5To9.map fun tU =>
    match cubicSecantQ5To9DI tTree node512 (DInterval.neg a0MaxPt) o0uPt tU,
          cubicSecantQ5To9DI tTree node512 (DInterval.neg o1uPt) a1MaxPt tU with
    | some (c20I, c30I), some (c21I, c31I) =>
      let p0S := SInt.max (DInterval.ofURat ⟨1, 20⟩).hi
        (DInterval.add (DInterval.ofNat 1) (DInterval.mul c20I s0mI)).hi
      let p1S := SInt.max (DInterval.ofURat ⟨1, 20⟩).hi
        (DInterval.add (DInterval.ofNat 1) (DInterval.mul c21I s1mI)).hi
      let p0Pt := ptDI p0S
      let p1Pt := ptDI p1S
      if p0Pt.posGuard && p1Pt.posGuard then
        let r0V := Grid16.map (fun v =>
          (DInterval.divPos
            (diMaxZero5To9 (DInterval.sub (DInterval.add (DInterval.ofNat 1) (DInterval.mul (ptDI c20I.hi) v.s0))
              (DInterval.mul c30I v.m0))) p0Pt).hi) verts
        let r1V := Grid16.map (fun v =>
          (DInterval.divPos
            (diMaxZero5To9 (DInterval.sub (DInterval.add (DInterval.ofNat 1) (DInterval.mul (ptDI c21I.hi) v.s1))
              (DInterval.mul c31I v.m1))) p1Pt).hi) verts
        let byJ := buildList0ToN (fun j =>
          if Nat.beq j 0 then none
          else
            let w0I := DInterval.ofURat ⟨Nat.sub n j, n⟩
            let w1I := DInterval.ofURat ⟨j, n⟩
            let pProdPt := ptDI (DInterval.mul (DInterval.pow p0Pt (Nat.sub n j)) (DInterval.pow p1Pt j)).hi
            let gj := Grid16.zipWith (fun r0 r1 =>
              (DInterval.mul pProdPt
                (DInterval.pow (DInterval.add (DInterval.mul w0I (ptDI r0)) (DInterval.mul w1I (ptDI r1))) n)).hi) r0V r1V
            Grid16.forceSInt gj fun g' => some g') n
        some (tU, byJ)
      else none
    | _, _ => none

/-- Assembles `CellCountPrecompDI` matching `build_cell_count_precomp_di`. -/
def buildCellCountPrecomp5To9DI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (n : Nat) (plU puU s0lU s0uU s1lU s1uU a0MinU a0MaxU a1MinU a1MaxU : URat)
    (rlLo : SInt) (rUrat : URat) (rcapI : DInterval) (useDef : Bool) (dcapHi : SInt) :
    Option CellCountPrecompDI :=
  cond (Nat.ble 1 n && plU.valid && puU.valid && s0lU.valid && s0uU.valid &&
      s1lU.valid && s1uU.valid && a0MinU.valid && a0MaxU.valid &&
      a1MinU.valid && a1MaxU.valid && rUrat.valid && (!useDef || !dcapHi.neg))
    (let plI := DInterval.ofURat plU
     let puI := DInterval.ofURat puU
     let s0lI := DInterval.ofURat s0lU
     let s0uI := DInterval.ofURat s0uU
     let s1lI := DInterval.ofURat s1lU
     let s1uI := DInterval.ofURat s1uU
     let (vI, qlI, quI) := vBounds5To9DI plU puU plI puI
     cond (plI.posGuard && qlI.posGuard && vI.posGuard)
       (let slI := DInterval.add (DInterval.mul qlI s0lI) (DInterval.mul plI s1lI)
        let suI := DInterval.add (DInterval.mul quI s0uI) (DInterval.mul puI s1uI)
        let h2Lo := SInt.add vI.lo slI.lo
        let h2Hi := SInt.add vI.hi suI.hi
        cond (SInt.blt SInt.zero h2Lo && SInt.ble h2Lo h2Hi)
          (Option.bind (sqrtCheckedFast5To9 (ptDI h2Lo)) fun sqLo =>
           Option.bind (sqrtCheckedFast5To9 (ptDI h2Hi)) fun sqHi =>
             let hlPt := ptDI sqLo.lo
             let huPt := ptDI sqHi.hi
             let hl3Lo := (DInterval.pow hlPt 3).lo
             let hu3Hi := (DInterval.pow huPt 3).hi
             cond (hlPt.posGuard && SInt.blt SInt.zero hl3Lo && SInt.ble hl3Lo hu3Hi)
               (let rI := DInterval.ofURat rUrat
                let o0lLo := SInt.maxZero (DInterval.sub (DInterval.mul hlPt rI) puI).lo
                let o0uHi := (DInterval.sub (DInterval.mul huPt rI) plI).hi
                let o1lLo := SInt.maxZero (DInterval.sub (DInterval.mul hlPt rI) quI).lo
                let o1uHi := (DInterval.sub (DInterval.mul huPt rI) qlI).hi
                cond (!SInt.blt o0uHi SInt.zero && !SInt.blt o1uHi SInt.zero)
                  (let a0MinI := DInterval.ofURat a0MinU
                   let a0MaxI := DInterval.ofURat a0MaxU
                   let a1MinI := DInterval.ofURat a1MinU
                   let a1MaxI := DInterval.ofURat a1MaxU
                   let o0uPt := ptDI o0uHi
                   let o1uPt := ptDI o1uHi
                   let a0MaxPt := ptDI a0MaxI.hi
                   let a1MaxPt := ptDI a1MaxI.hi
                   let s0mI := DInterval.ofURat (uratMidReduced s0lU s0uU)
                   let s1mI := DInterval.ofURat (uratMidReduced s1lU s1uU)
                   let verts := buildTrapezoid16VertsDI s0lU s1lU
                     s0lI s0uI s0mI s1lI s1uI s1mI o0uPt o1uPt a0MaxPt a1MaxPt
                   let pmI := DInterval.divNat (DInterval.add plI puI) 2
                   let qmI := DInterval.sub (DInterval.ofNat 1) pmI
                   let epI := DInterval.divNat (DInterval.sub puI plI) 2
                   let vlPt := ptDI vI.lo
                   let vuPt := ptDI vI.hi
                   let v1m2vI := v1m2vBounds5To9DI vI
                   Option.bind (buildRVertsLoDI verts pmI qmI epI vlPt vuPt quI puI huPt hl3Lo hu3Hi) fun rVertsLo =>
                   Option.bind (buildHRhoAndDef16DI verts plI puI vI qlI quI s0lI s0uI s1lI s1uI
                       a0MinI a0MaxPt a1MinI a1MaxPt pmI qmI epI vlPt vuPt v1m2vI rcapI useDef dcapHi) fun ⟨hRhoLo, hDefLo⟩ =>
                     let rConstLo := SInt.max (DInterval.ofNat 1).lo rlLo
                     let useR4dOk := Grid16.all (fun rv => SInt.blt (DInterval.ofURat ⟨1, 4⟩).hi rv) rVertsLo
                     let bPmf := buildList0ToN (fun j => binomPmfBounds5To9DI n plU puU plI puI j) n
                     let sqnI := sqrtN5To9I n
                     Option.bind (checkOuterRays5To9DI tTree node512 n puI s0uI s1uI huPt (ptDI sqnI.hi) rConstLo bPmf) fun ⟨rayNegOk, rayPosOk⟩ =>
                       let vjVerts := buildList0ToN (fun j =>
                         Grid16.map (fun v => DInterval.add (DInterval.mulNat (Nat.sub n j) v.s0) (DInterval.mulNat j v.s1)) verts) n
                       let vjM := buildList0ToN (fun j =>
                         DInterval.add (DInterval.mulNat (Nat.sub n j) s0mI) (DInterval.mulNat j s1mI)) n
                       let vjHi := buildList0ToN (fun j =>
                         (DInterval.add (DInterval.mulNat (Nat.sub n j) s0uI) (DInterval.mulNat j s1uI)).hi) n
                       let m3Verts := buildList0ToN (fun j =>
                         Grid16.map (fun v => DInterval.add (DInterval.mulNat (Nat.sub n j) v.m0) (DInterval.mulNat j v.m1)) verts) n
                       let m4VertsHi := buildM4VertsHiListDI n verts a0MinI a0MaxPt a1MinI a1MaxPt o0lLo o0uHi o1lLo o1uHi
                       let mgf1Table := buildMgf1TableDI tTree node512 n verts s0mI s1mI o0uPt a1MaxPt
                       let mgf2Table := buildMgf2TableDI tTree node512 n verts s0mI s1mI o0uPt o1uPt a0MaxPt a1MaxPt
                       some ⟨n, plU, puU, plI, puI, pmI, qmI, epI, vI, qlI, quI,
                         s0lI, s0uI, s0mI, s1lI, s1uI, s1mI, hlPt, huPt,
                         o0lLo, o0uHi, o1lLo, o1uHi, a0MinI, a0MaxPt, a1MinI, a1MaxPt,
                         verts, rVertsLo, rConstLo, useR4dOk, hRhoLo, hDefLo, useDef,
                         bPmf, sqnI, rayNegOk, rayPosOk, vjVerts, vjM, vjHi,
                         m3Verts, m4VertsHi, mgf1Table, mgf2Table⟩)
                  none)
               none)
          none)
       none)
    none

/-- `base_code = 0` (`min(monotone, hm_taylor)`). -/
def evalBaseVecCode0DI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (pre : CellCountPrecompDI) (ke : Nat) (ulI : DInterval) : Option (Grid16 SInt) :=
  let n := pre.n
  let numLo := DInterval.sub (DInterval.add (DInterval.ofNat ke) ulI) (DInterval.mulNat n pre.puI)
  let denM := DInterval.mul pre.sqnI (if numLo.lo.neg then pre.hlPt else pre.huPt)
  cond (denM.posGuard && SInt.ble denM.lo denM.hi)
    (let xLoM := (divIccPosDI numLo denM).lo
     let cdfM := gaussCDFLoFastDI tTree node512 xLoM
     let bkPlHi := binomCdfHi5To9DI n pre.plI ke
     let monoHi := SInt.sub bkPlHi cdfM
     if Nat.ble n ke then
       forceHighSInt monoHi fun m => some (Grid16.const m)
     else
       let hmI := DInterval.divNat (DInterval.add pre.hlPt pre.huPt) 2
       let ehI := DInterval.divNat (DInterval.sub pre.huPt pre.hlPt) 2
       let sqnHm := DInterval.mul pre.sqnI hmI
       let hm2 := DInterval.sq hmI
       let denH := DInterval.mul (ptDI pre.sqnI.lo) (DInterval.mul pre.hlPt hmI)
       if hmI.posGuard && sqnHm.posGuard && SInt.ble sqnHm.lo sqnHm.hi && hm2.posGuard && denH.posGuard then
         let numM := DInterval.sub (DInterval.add (DInterval.ofNat ke) ulI) (DInterval.mulNat n pre.pmI)
         let xmI := divIccPosDI numM sqnHm
         let bkPmHi := binomCdfHi5To9DI n pre.pmI ke
         let gmHi := SInt.sub bkPmHi (gaussCDFLoFastDI tTree node512 xmI.lo)
         let dBkM := DInterval.neg (DInterval.mulNat n (binomTerm5To9DI (Nat.sub n 1) pre.pmI ke))
         let xmAbs := diAbs5To9 xmI
         let pdfXm := gaussPDFAbsFastDI tTree node512 xmAbs.lo xmAbs.hi
         let gpM := DInterval.add dBkM (DInterval.mul (DInterval.divPos pre.sqnI hmI) pdfXm)
         let g2Max := DInterval.add (DInterval.ofNat (Nat.mul n (Nat.sub n 1)))
           (DInterval.mul (DInterval.divPos (DInterval.ofNat n) hm2) phi1Hi5To9I)
         let hPen := (DInterval.divPos
           (DInterval.mul phi0Hi5To9I (DInterval.mul (DInterval.add (diAbs5To9 numM) (DInterval.mulNat n pre.epI)) ehI))
           denH).hi
         let tayHi := SInt.add
           (SInt.add gmHi (DInterval.mul (diAbs5To9 gpM) pre.epI).hi)
           (SInt.add (DInterval.divNat (DInterval.mul g2Max (DInterval.sq pre.epI)) 2).hi hPen)
         forceHighSInt (SInt.min monoHi tayHi) fun b => some (Grid16.const b)
       else
         forceHighSInt monoHi fun m => some (Grid16.const m))
    none

/-- `base_code = 1` (`bernoulli_gaussian_mvt_s_affine_le`). -/
def evalBaseVecCode1DI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (pre : CellCountPrecompDI) (ke : Nat) (ulI : DInterval) : Option (Grid16 SInt) :=
  let n := pre.n
  let kEff := Nat.min ke n
  let vmI := DInterval.mul pre.pmI pre.qmI
  cond (vmI.nonnegGuard && pre.vI.nonnegGuard && (ptDI pre.vI.lo).nonnegGuard && pre.sqnI.posGuard)
    (Option.bind (sqrtCheckedFast5To9 vmI) fun sqVm =>
     Option.bind (sqrtCheckedFast5To9 (ptDI pre.vI.lo)) fun sqVl =>
     Option.bind (sqrtCheckedFast5To9 pre.vI) fun sqVI =>
       let denSc := DInterval.mulNat 2 (DInterval.mul (ptDI pre.vI.lo) sqVl)
       let sqnVm := DInterval.mul pre.sqnI sqVm
       let sqnVI := DInterval.mul pre.sqnI sqVI
       let v32I := DInterval.mul pre.vI sqVI
       cond (sqVm.posGuard && sqVl.posGuard && sqVI.posGuard && denSc.posGuard &&
           sqnVm.posGuard && SInt.ble sqnVm.lo sqnVm.hi &&
           sqnVI.posGuard && SInt.ble sqnVI.lo sqnVI.hi &&
           v32I.posGuard && SInt.ble v32I.lo v32I.hi && SInt.ble pre.sqnI.lo pre.sqnI.hi)
         (let zmI := DInterval.sub (DInterval.add (DInterval.ofNat kEff) ulI) (DInterval.mulNat n pre.pmI)
          let absZHi := DInterval.add (diAbs5To9 zmI) (DInterval.mulNat n pre.epI)
          let sCoeffHi := (DInterval.divPos
            (DInterval.mul phi0Hi5To9I (DInterval.divPos absZHi (ptDI pre.sqnI.lo))) denSc).hi
          let cs0Pt := ptDI (DInterval.mul pre.quI (ptDI sCoeffHi)).hi
          let cs1Pt := ptDI (DInterval.mul pre.puI (ptDI sCoeffHi)).hi
          let xmI := divIccPosDI zmI sqnVm
          let bkPmHi := binomCdfHi5To9DI n pre.pmI kEff
          let gmHi := SInt.sub bkPmHi (gaussCDFLoFastDI tTree node512 xmI.lo)
          let pBoxI : DInterval := ⟨pre.plI.lo, pre.puI.hi⟩
          let zxI := DInterval.sub (DInterval.add (DInterval.ofNat kEff) ulI) (DInterval.mulNat n pBoxI)
          let xArgI := divIccPosDI zxI sqnVI
          let dpsiI := divIccPosDI (DInterval.sub pBoxI (DInterval.ofURat ⟨1, 2⟩)) v32I
          let dxI := divIccPosDI
            (DInterval.add (DInterval.neg (DInterval.divPos (DInterval.ofNat n) sqVI)) (DInterval.mul zxI dpsiI))
            pre.sqnI
          let xaAbs := diAbs5To9 xArgI
          let pdfI := gaussPDFAbsFastDI tTree node512 xaAbs.lo xaAbs.hi
          let dBkI := if Nat.blt ke n then
            DInterval.neg (DInterval.mulNat n (binomPmfBounds5To9DI (Nat.sub n 1) pre.plU pre.puU pre.plI pre.puI ke))
            else DInterval.zero
          let gpHi := (diAbs5To9 (DInterval.sub dBkI (DInterval.mul pdfI dxI))).hi
          let c0Hi := SInt.add gmHi (DInterval.mul (ptDI gpHi) pre.epI).hi
          let g := Grid16.map (fun v =>
            SInt.add c0Hi (SInt.add (DInterval.mul cs0Pt v.s0).hi (DInterval.mul cs1Pt v.s1).hi)) pre.verts
          Grid16.forceSInt g fun g' => some g')
         none)
    none

def evalBaseVec5To9DI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (pre : CellCountPrecompDI) (ke : Nat) (ulI : DInterval) (baseCode : Nat) :
    Option (Grid16 SInt) :=
  if Nat.beq baseCode 0 then evalBaseVecCode0DI tTree node512 pre ke ulI
  else if Nat.beq baseCode 1 then evalBaseVecCode1DI tTree node512 pre ke ulI
  else none

/-- Incoming upper-bound candidate evaluator (`codes 0..14`). -/
def evalIncJVec5To9DI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (pre : CellCountPrecompDI) (ke j : Nat) (uuI : DInterval) (incCode : Nat) :
    Option (Grid16 SInt) :=
  if Nat.beq incCode 0 then
    some (Grid16.const (DInterval.ofNat 1).hi)
  else
    let djI := DInterval.sub (DInterval.ofNat (Nat.sub j ke)) uuI
    let dj2I := DInterval.sq djI
    cond (djI.posGuard && dj2I.posGuard)
      (Option.bind (listGetOpt pre.vjVerts j) fun vjV =>
       if Nat.beq incCode 1 then
         Grid16.forceSInt (Grid16.map (fun v => (DInterval.divPos v dj2I).hi) vjV) fun g => some g
       else if Nat.beq incCode 2 then
         Option.bind (listGetOpt pre.vjHi j) fun vh =>
           let vhPt := ptDI vh
           let den := DInterval.add vhPt dj2I
           cond den.posGuard
             (forceHighSInt (DInterval.divPos vhPt den).hi fun c => some (Grid16.const c))
             none
       else if Nat.beq incCode 3 then
         Option.bind (listGetOpt pre.vjM j) fun vmI =>
           let den := DInterval.add vmI dj2I
           let den2 := DInterval.sq den
           cond (den.posGuard && den2.posGuard)
             (let c0I := DInterval.divPos vmI den
              let c1I := DInterval.divPos dj2I den2
              let g := Grid16.map (fun v => (DInterval.add c0I (DInterval.mul c1I (DInterval.sub v vmI))).hi) vjV
              Grid16.forceSInt g fun g' => some g')
             none
       else if Nat.ble 4 incCode && Nat.ble incCode 6 then
         Option.bind (listGetOpt qcRmults5To9 (Nat.sub incCode 4)) fun rmU =>
         Option.bind (listGetOpt pre.vjM j) fun vmI =>
         Option.bind (listGetOpt pre.m3Verts j) fun m3J =>
           cond vmI.posGuard
             (let rPt := ptDI (DInterval.neg (DInterval.mul (DInterval.divPos vmI djI) (DInterval.ofURat rmU))).lo
              let rYj := ptDI (DInterval.add
                (DInterval.mulNat (Nat.sub pre.n j) (ptDI pre.o0uHi))
                (DInterval.mulNat j pre.a1MaxPt)).hi
              Option.bind (quasiconcaveCubicCoeffs5To9DI rPt djI rYj) fun ⟨bI, c2I, c0I⟩ =>
                let g := Grid16.zipWith (fun m3 v =>
                  (DInterval.add (DInterval.add (DInterval.mul bI m3) (DInterval.mul c2I v)) c0I).hi) m3J vjV
                Grid16.forceSInt g fun g' => some g')
             none
       else if Nat.ble 7 incCode && Nat.ble incCode 11 then
         Option.bind (listGetOpt pre.mgf1Table (Nat.sub incCode 7)) fun entryOpt =>
         Option.bind entryOpt fun ⟨tU, byJ⟩ =>
         Option.bind (listGetOpt byJ j) fun facOpt =>
         Option.bind facOpt fun facV =>
           let etPt := ptDI (expNegHiFastDI tTree node512 (DInterval.mul (DInterval.ofURat tU) djI).lo)
           Grid16.forceSInt (Grid16.map (fun fv => (DInterval.mul etPt (ptDI fv)).hi) facV) fun g' => some g'
       else if Nat.ble 12 incCode && Nat.ble incCode 14 then
         Option.bind (listGetOpt pre.mgf2Table (Nat.sub incCode 12)) fun entryOpt =>
         Option.bind entryOpt fun ⟨tU, byJ⟩ =>
         Option.bind (listGetOpt byJ j) fun facOpt =>
         Option.bind facOpt fun facV =>
           let etPt := ptDI (expNegHiFastDI tTree node512 (DInterval.mul (DInterval.ofURat tU) djI).lo)
           Grid16.forceSInt (Grid16.map (fun fv => (DInterval.mul etPt (ptDI fv)).hi) facV) fun g' => some g'
       else none)
      none

/-- Outgoing `codes 1..6` (`u < 0`: Chebyshev / Cantelli / quasiconcave cubic). -/
def evalOutVec1To6DI (pre : CellCountPrecompDI) (ke : Nat) (uuI : DInterval) (outCode : Nat) :
    Option (Grid16 SInt) :=
  let dkI := DInterval.neg uuI
  let dk2I := DInterval.sq dkI
  cond (dkI.posGuard && dk2I.posGuard)
    (Option.bind (listGetOpt pre.vjVerts ke) fun vkV =>
     let oneI := DInterval.ofNat 1
     if Nat.beq outCode 1 then
       Grid16.forceSInt (Grid16.map (fun v => (DInterval.sub oneI (DInterval.divPos v dk2I)).lo) vkV) fun g => some g
     else if Nat.beq outCode 2 then
       Option.bind (listGetOpt pre.vjM ke) fun vmI =>
         let den := DInterval.add vmI dk2I
         let den2 := DInterval.sq den
         cond (den.posGuard && den2.posGuard)
           (let c0I := DInterval.divPos vmI den
            let c1I := DInterval.divPos dk2I den2
            let g := Grid16.map (fun v =>
              (DInterval.sub oneI (DInterval.add c0I (DInterval.mul c1I (DInterval.sub v vmI)))).lo) vkV
            Grid16.forceSInt g fun g' => some g')
           none
     else if Nat.beq outCode 3 then
       Option.bind (listGetOpt pre.vjHi ke) fun vh =>
         let vhPt := ptDI vh
         let den := DInterval.add vhPt dk2I
         cond den.posGuard
           (forceHighSInt (DInterval.sub oneI (DInterval.divPos vhPt den)).lo fun c => some (Grid16.const c))
           none
     else
       Option.bind (listGetOpt qcRmults5To9 (Nat.sub outCode 4)) fun rmU =>
       Option.bind (listGetOpt pre.vjM ke) fun vmI =>
       Option.bind (listGetOpt pre.m3Verts ke) fun m3K =>
         cond vmI.posGuard
           (let rPt := ptDI (DInterval.neg (DInterval.mul (DInterval.divPos vmI dkI) (DInterval.ofURat rmU))).lo
            let rYk := ptDI (DInterval.add
              (DInterval.mulNat (Nat.sub pre.n ke) (ptDI pre.o0uHi))
              (DInterval.mulNat ke pre.a1MaxPt)).hi
            Option.bind (quasiconcaveCubicCoeffs5To9DI rPt dkI rYk) fun ⟨bI, c2I, c0I⟩ =>
              let g := Grid16.zipWith (fun m3 v =>
                (DInterval.sub oneI (DInterval.add (DInterval.add (DInterval.mul bI m3) (DInterval.mul c2I v)) c0I)).lo) m3K vkV
              Grid16.forceSInt g fun g' => some g')
           none)
    none

/-- Outgoing `codes 7..10` (`prob_commonNoiseSum_gt_ge_single_event`). -/
def evalOutVec7To10DI (pre : CellCountPrecompDI) (ke : Nat) (uuI : DInterval) (outCode : Nat) :
    Option (Grid16 SInt) :=
  cond (Nat.ble 1 ke && pre.s1lI.posGuard)
    (Option.bind (listGetOpt out1OfKBws5To9 (Nat.sub outCode 7)) fun bwU =>
       let bwI := DInterval.ofURat bwU
       let bReqI := DInterval.add (DInterval.add uuI bwI) (DInterval.mulNat (Nat.sub ke 1) pre.a1MaxPt)
       let o1uPt := ptDI pre.o1uHi
       let rwLoOpt : Option SInt :=
         if SInt.blt bReqI.hi (DInterval.neg pre.a1MaxPt).lo then
           some (DInterval.ofNat 1).lo
         else if SInt.blt bReqI.hi pre.o1lLo then
           let bwHi := bReqI.hi
           let a1BwHi := mulNonnegIccHiDI pre.a1MinI.lo pre.a1MaxPt.hi bwHi
           let numLo := SInt.sub pre.s1lI.lo a1BwHi
           let denI := DInterval.mul (DInterval.add o1uPt pre.a1MaxPt) (DInterval.sub o1uPt (ptDI bwHi))
           if SInt.blt SInt.zero numLo && denI.posGuard then
             some (SInt.min (DInterval.ofNat 1).lo (DInterval.divPos (ptDI numLo) denI).lo)
           else none
         else none
       Option.bind rwLoOpt fun rwLo =>
         let v0Hi := DInterval.mulNat (Nat.sub pre.n ke) pre.s0uI
         let bw2 := DInterval.sq bwI
         let den1 := DInterval.add v0Hi bw2
         let den2 := DInterval.add bwI (DInterval.mulNat (Nat.sub pre.n ke) pre.a0MaxPt)
         cond (den1.posGuard && den2.posGuard)
           (let pu0Lo := SInt.max (DInterval.divPos bw2 den1).lo (DInterval.divPos bwI den2).lo
            let oneMRwHi := DInterval.sub (DInterval.ofNat 1) (ptDI rwLo)
            let facLo := (DInterval.sub (DInterval.ofNat 1) (DInterval.pow oneMRwHi ke)).lo
            let wLo := (DInterval.mul (ptDI facLo) (ptDI pu0Lo)).lo
            forceHighSInt wLo fun w => some (Grid16.const w))
           none)
    none

/-- Outgoing `codes 11..16` (`prob_commonNoiseSum_gt_ge_two_copies`). -/
def evalOutVec11To16DI (pre : CellCountPrecompDI) (ke : Nat) (uuI : DInterval)
    (outCode q0Code : Nat) : Option (Grid16 SInt) :=
  cond (Nat.ble 2 ke && pre.a1MaxPt.posGuard && pre.s1mI.posGuard)
    (let bwIdx := Nat.div (Nat.sub outCode 11) 3
     let rIdx := Nat.mod (Nat.sub outCode 11) 3
     Option.bind (listGetOpt out2OfKBws5To9 bwIdx) fun bwU =>
       let bwI := DInterval.ofURat bwU
       let bReqI := DInterval.divNat
         (DInterval.add (DInterval.add uuI bwI) (DInterval.mulNat (Nat.sub ke 2) pre.a1MaxPt)) 2
       let dU1I := DInterval.neg bReqI
       let rGuessPt := ptDI (DInterval.neg (DInterval.divPos pre.s1mI pre.a1MaxPt)).lo
       let rPt :=
         if Nat.beq rIdx 0 then ptDI (DInterval.mul rGuessPt (DInterval.ofURat ⟨23, 20⟩)).lo
         else if Nat.beq rIdx 1 then rGuessPt
         else ptDI (DInterval.divNat (DInterval.add rGuessPt (ptDI dU1I.lo)) 2).lo
       Option.bind (quasiconcaveCubicCoeffs5To9DI rPt dU1I pre.a1MaxPt) fun ⟨bI, c2I, c0I⟩ =>
         let qHiVerts := Grid16.map (fun v =>
           (DInterval.add (DInterval.add (DInterval.mul bI v.m1) (DInterval.mul c2I v.s1)) c0I).hi) pre.verts
         let v0Hi := DInterval.mulNat (Nat.sub pre.n ke) pre.s0uI
         let bw2 := DInterval.sq bwI
         let den1 := DInterval.add v0Hi bw2
         let den2 := DInterval.add bwI (DInterval.mulNat (Nat.sub pre.n ke) pre.a0MaxPt)
         cond (den1.posGuard && den2.posGuard)
           (let pu0Pt := ptDI (SInt.max (DInterval.divPos bw2 den1).lo (DInterval.divPos bwI den2).lo)
            if Nat.ble 3 ke then
              let g := Grid16.map (fun qv => (DInterval.mul pu0Pt (ptDI (concaveF2Lo5To9DI qv))).lo) qHiVerts
              Grid16.forceSInt g fun g' => some g'
            else
              cond (Nat.blt q0Code 4096)
                (let q0I := DInterval.ofURat ⟨q0Code, 4096⟩
                 let omq0 := DInterval.sub (DInterval.ofNat 1) q0I
                 let omq0_2 := DInterval.sq omq0
                 let twoOmq0 := DInterval.mulNat 2 omq0
                 let g := Grid16.map (fun qv =>
                   (DInterval.mul pu0Pt (DInterval.sub omq0_2 (DInterval.mul twoOmq0 (DInterval.sub (ptDI qv) q0I)))).lo) qHiVerts
                 Grid16.forceSInt g fun g' => some g')
                none)
           none)
    none

/-- Outgoing `codes 17..22` (`prob_gt_ge_outgoingQuartic`). -/
def evalOutVec17To22DI (pre : CellCountPrecompDI) (ke : Nat) (uuI : DInterval) (outCode : Nat) :
    Option (Grid16 SInt) :=
  Option.bind (listGetOpt outQuarticAqs5To9 (Nat.sub outCode 17)) fun aqU =>
  Option.bind (listGetOpt pre.m4VertsHi ke) fun m4Hi =>
  Option.bind (listGetOpt pre.m3Verts ke) fun m3K =>
  Option.bind (listGetOpt pre.vjVerts ke) fun vkK =>
    let aqI := DInterval.ofURat aqU
    let aq2 := DInterval.sq aqI
    let aq3 := DInterval.mul aq2 aqI
    let aq4 := DInterval.sq aq2
    let den := DInterval.mul kQuarticHi5To9I aq4
    cond (aqI.posGuard && den.posGuard && SInt.ble den.lo den.hi)
      (forceHighDI den fun denF =>
       forceHighDI (DInterval.sq uuI) fun u2 =>
       forceHighDI (DInterval.sq u2) fun u4 =>
       forceHighDI (DInterval.sub (DInterval.mulNat 3 aq2) (DInterval.mulNat 6 u2)) fun cV =>
       forceHighDI (DInterval.sub
         (DInterval.add (DInterval.neg u4) (DInterval.mulNat 3 (DInterval.mul aq2 u2)))
         (DInterval.mulNat 2 (DInterval.mul aq3 uuI))) fun c0 =>
       forceHighDI (DInterval.mulNat 4 uuI) fun fourU =>
         let g := Grid16.zipWith3 (fun m4 m3 vk =>
           let numIv := DInterval.add
             (DInterval.add (DInterval.neg (ptDI m4)) (DInterval.mul fourU m3))
             (DInterval.add (DInterval.mul cV vk) c0)
           (divIccPosDI numIv denF).lo) m4Hi m3K vkK
         Grid16.forceSInt g fun g' => some g')
      none

def evalOutVecLo5To9DI (pre : CellCountPrecompDI) (ke : Nat) (uuI : DInterval)
    (outCode q0Code : Nat) : Option (Grid16 SInt) :=
  if Nat.beq outCode 0 then some (Grid16.const SInt.zero)
  else if Nat.ble 1 outCode && Nat.ble outCode 6 then evalOutVec1To6DI pre ke uuI outCode
  else if Nat.ble 7 outCode && Nat.ble outCode 10 then evalOutVec7To10DI pre ke uuI outCode
  else if Nat.ble 11 outCode && Nat.ble outCode 16 then evalOutVec11To16DI pre ke uuI outCode q0Code
  else if Nat.ble 17 outCode && Nat.ble outCode 22 then evalOutVec17To22DI pre ke uuI outCode
  else none

/-! ## 7. Packed `Nat` `uStream` Decoder & `CellTree5To9` Verifier -/

@[inline] def readBits5To9 (s width : Nat) : Nat × Nat :=
  let m := Nat.shiftLeft 1 width
  (Nat.mod s m, Nat.div s m)

/-- Verifies all 16 vertices of `whole_cell_lagrangian_count_lt` on one `(k, u)` leaf. -/
def checkVerticesLagrangian5To9DI (pre : CellCountPrecompDI) (fRawHi : Grid16 SInt)
    (useR4d : Bool) (lam1Q lam2Q : Nat) : Bool :=
  (!useR4d || pre.useR4dOk) &&
  (pre.useDef || Nat.beq lam2Q 0) &&
  forceHighDI (DInterval.ofURat ⟨lam1Q, 4096⟩) fun lam1I =>
  forceHighDI (DInterval.ofURat ⟨lam2Q, 4096⟩) fun lam2I =>
    let sqnHiPt := ptDI pre.sqnI.hi
    let rGrid := if useR4d then pre.rVertsLo else Grid16.const pre.rConstLo
    let checkOne := fun (fHi rLo hrLo hdLo : SInt) =>
      let rPt := ptDI rLo
      rPt.posGuard &&
      let pen1Lo := (DInterval.mul lam1I (ptDI hrLo)).lo
      let pen2Lo := if pre.useDef then (DInterval.mul lam2I (ptDI hdLo)).lo else SInt.zero
      let fLagHi := SInt.maxZero (SInt.sub (SInt.sub fHi pen1Lo) pen2Lo)
      let scoreHi := (DInterval.mul sqnHiPt (DInterval.divPos (ptDI fLagHi) rPt)).hi
      SInt.blt scoreHi target4097Lo
    let okGrid := Grid16.zipWith (fun okF hdLo => okF hdLo)
      (Grid16.zipWith3 (fun fHi rLo hrLo => fun hdLo => checkOne fHi rLo hrLo hdLo)
        fRawHi rGrid pre.hRhoLo)
      pre.hDefLo
    Grid16.all id okGrid

/-- Accumulates incoming `∑_{j=ke+1}^n bj_hi * aj_hi` from `uStream`. -/
def evalIncomingSumLoopDI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (pre : CellCountPrecompDI) (ke : Nat) (uuePt : DInterval) :
    Nat → Nat → Grid16 SInt → Nat → Option (Grid16 SInt × Nat)
  | 0, _, acc, s => some (acc, s)
  | rem + 1, j, acc, s =>
    let (incCode, s1) := readBits5To9 s 4
    Option.bind (evalIncJVec5To9DI tTree node512 pre ke j uuePt incCode) fun ajHi =>
    Option.bind (listGetOpt pre.bPmf j) fun bjI =>
      let bjPt := ptDI bjI.hi
      let acc' := Grid16.zipWith (fun ac aj => SInt.add ac (DInterval.mul bjPt (ptDI aj)).hi) acc ajHi
      Grid16.forceSInt acc' fun accF =>
      forceHighNat s1 fun s1F =>
        evalIncomingSumLoopDI tTree node512 pre ke uuePt rem (Nat.add j 1) accF s1F

/-- Decodes and verifies a single `(k, [ul, uu])` leaf from `uStream`. -/
def verifyULeaf5To9DI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (pre : CellCountPrecompDI) (k : Nat) (ulI uuI : DInterval) (s : Nat) : Option Nat :=
  let n := pre.n
  let (modeCode, s1) := readBits5To9 s 2
  forceHighNat modeCode fun modeCode =>
  forceHighNat s1 fun s1 =>
  let modeOpt : Option (Nat × DInterval × DInterval) :=
    if Nat.beq modeCode 0 then
      some (k, ptDI ulI.lo, ptDI uuI.hi)
    else if Nat.beq modeCode 1 then
      if Nat.ble 1 k then
        some (Nat.sub k 1, DInterval.add (ptDI ulI.lo) (DInterval.ofNat 1),
          DInterval.add (ptDI uuI.hi) (DInterval.ofNat 1))
      else none
    else if Nat.beq modeCode 2 then
      if Nat.ble (Nat.add k 1) n then
        some (Nat.add k 1, DInterval.sub (ptDI ulI.lo) (DInterval.ofNat 1),
          DInterval.sub (ptDI uuI.hi) (DInterval.ofNat 1))
      else none
    else none
  Option.bind modeOpt fun ⟨ke, ulePt, uuePt⟩ =>
  forceHighNat ke fun ke =>
  forceHighDI ulePt fun ulePt =>
  forceHighDI uuePt fun uuePt =>
    let (baseCode, s2) := readBits5To9 s1 1
    forceHighNat baseCode fun baseCode =>
    forceHighNat s2 fun s2 =>
    let (useR4dBit, s3) := readBits5To9 s2 1
    forceHighNat useR4dBit fun useR4dBit =>
    forceHighNat s3 fun s3 =>
    Option.bind (evalBaseVec5To9DI tTree node512 pre ke ulePt baseCode) fun bvec =>
    Option.bind (evalIncomingSumLoopDI tTree node512 pre ke uuePt
        (Nat.sub n ke) (Nat.add ke 1) (Grid16.const SInt.zero) s3) fun ⟨incHi, s4⟩ =>
    forceHighNat s4 fun s4 =>
      let (outCode, s5) := readBits5To9 s4 5
      forceHighNat outCode fun outCode =>
      forceHighNat s5 fun s5 =>
      let (q0Code, s6) :=
        if Nat.ble 11 outCode && Nat.ble outCode 16 && Nat.beq ke 2 then readBits5To9 s5 12
        else (0, s5)
      forceHighNat q0Code fun q0Code =>
      forceHighNat s6 fun s6 =>
      Option.bind (evalOutVecLo5To9DI pre ke uuePt outCode q0Code) fun lkLo =>
      Option.bind (listGetOpt pre.bPmf ke) fun bkI =>
        let (lam1Q, s7) := readBits5To9 s6 20
        forceHighNat lam1Q fun lam1Q =>
        forceHighNat s7 fun s7 =>
        let (lam2Q, s8) := readBits5To9 s7 20
        forceHighNat lam2Q fun lam2Q =>
        forceHighNat s8 fun s8 =>
        let bkLoPt := ptDI bkI.lo
        let fRawHi := Grid16.zipWith3 (fun bv lk ic =>
          let negOutHi := (DInterval.mul bkLoPt (ptDI (SInt.negate lk))).hi
          SInt.add (SInt.add bv negOutHi) ic) bvec lkLo incHi
        cond (checkVerticesLagrangian5To9DI pre fRawHi (Nat.beq useR4dBit 1) lam1Q lam2Q)
          (some s8)
          none

/-- Non-recursive step combinator so `uFuel = 12` dispatches via flat `def`s without `brecOn`. -/
def verifyUStreamStep5To9DI (child : DInterval → DInterval → Nat → Option Nat)
    (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (pre : CellCountPrecompDI) (k : Nat) (ulI uuI : DInterval) (s : Nat) : Option Nat :=
  let (tag, s1) := readBits5To9 s 1
  if Nat.beq tag 1 then
    forceHighDI (DInterval.divNat (DInterval.add ulI uuI) 2) fun umI =>
    forceHighNat s1 fun s1F =>
      Option.bind (child ulI umI s1F) fun s2 =>
      forceHighNat s2 fun s2F =>
        child umI uuI s2F
  else
    forceHighNat s1 fun s1F =>
      verifyULeaf5To9DI tTree node512 pre k ulI uuI s1F

def verifyUStreamD0 (_ : TransBinTree TransNodeDI) (_ : TransNodeDI)
    (_ : CellCountPrecompDI) (_ : Nat) (_ _ : DInterval) (_ : Nat) : Option Nat := none
def verifyUStreamD1 (t : TransBinTree TransNodeDI) (nd : TransNodeDI) (p : CellCountPrecompDI) (k : Nat) :=
  verifyUStreamStep5To9DI (verifyUStreamD0 t nd p k) t nd p k
def verifyUStreamD2 (t : TransBinTree TransNodeDI) (nd : TransNodeDI) (p : CellCountPrecompDI) (k : Nat) :=
  verifyUStreamStep5To9DI (verifyUStreamD1 t nd p k) t nd p k
def verifyUStreamD3 (t : TransBinTree TransNodeDI) (nd : TransNodeDI) (p : CellCountPrecompDI) (k : Nat) :=
  verifyUStreamStep5To9DI (verifyUStreamD2 t nd p k) t nd p k
def verifyUStreamD4 (t : TransBinTree TransNodeDI) (nd : TransNodeDI) (p : CellCountPrecompDI) (k : Nat) :=
  verifyUStreamStep5To9DI (verifyUStreamD3 t nd p k) t nd p k
def verifyUStreamD5 (t : TransBinTree TransNodeDI) (nd : TransNodeDI) (p : CellCountPrecompDI) (k : Nat) :=
  verifyUStreamStep5To9DI (verifyUStreamD4 t nd p k) t nd p k
def verifyUStreamD6 (t : TransBinTree TransNodeDI) (nd : TransNodeDI) (p : CellCountPrecompDI) (k : Nat) :=
  verifyUStreamStep5To9DI (verifyUStreamD5 t nd p k) t nd p k
def verifyUStreamD7 (t : TransBinTree TransNodeDI) (nd : TransNodeDI) (p : CellCountPrecompDI) (k : Nat) :=
  verifyUStreamStep5To9DI (verifyUStreamD6 t nd p k) t nd p k
def verifyUStreamD8 (t : TransBinTree TransNodeDI) (nd : TransNodeDI) (p : CellCountPrecompDI) (k : Nat) :=
  verifyUStreamStep5To9DI (verifyUStreamD7 t nd p k) t nd p k
def verifyUStreamD9 (t : TransBinTree TransNodeDI) (nd : TransNodeDI) (p : CellCountPrecompDI) (k : Nat) :=
  verifyUStreamStep5To9DI (verifyUStreamD8 t nd p k) t nd p k
def verifyUStreamD10 (t : TransBinTree TransNodeDI) (nd : TransNodeDI) (p : CellCountPrecompDI) (k : Nat) :=
  verifyUStreamStep5To9DI (verifyUStreamD9 t nd p k) t nd p k
def verifyUStreamD11 (t : TransBinTree TransNodeDI) (nd : TransNodeDI) (p : CellCountPrecompDI) (k : Nat) :=
  verifyUStreamStep5To9DI (verifyUStreamD10 t nd p k) t nd p k
def verifyUStreamD12 (t : TransBinTree TransNodeDI) (nd : TransNodeDI) (p : CellCountPrecompDI) (k : Nat) :=
  verifyUStreamStep5To9DI (verifyUStreamD11 t nd p k) t nd p k

/-- Recursively verifies a binary `u`-subdivision tree on `[ulI, uuI]` from `uStream`. -/
def verifyUStreamAux5To9DI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (pre : CellCountPrecompDI) (k uFuel : Nat) (ulI uuI : DInterval) (s : Nat) : Option Nat :=
  match uFuel with
  | 0 => none
  | fuel' + 1 => verifyUStreamStep5To9DI (verifyUStreamAux5To9DI tTree node512 pre k fuel')
      tTree node512 pre k ulI uuI s

theorem verifyUStreamD12_eq (t : TransBinTree TransNodeDI) (nd : TransNodeDI)
    (p : CellCountPrecompDI) (k : Nat) :
    verifyUStreamD12 t nd p k = verifyUStreamAux5To9DI t nd p k 12 := by
  have h0 : verifyUStreamD0 t nd p k = verifyUStreamAux5To9DI t nd p k 0 := rfl
  have h1 : verifyUStreamD1 t nd p k = verifyUStreamAux5To9DI t nd p k 1 := by
    funext ul uu s; unfold verifyUStreamD1 verifyUStreamAux5To9DI; rw [h0]
  have h2 : verifyUStreamD2 t nd p k = verifyUStreamAux5To9DI t nd p k 2 := by
    funext ul uu s; unfold verifyUStreamD2 verifyUStreamAux5To9DI; rw [h1]
  have h3 : verifyUStreamD3 t nd p k = verifyUStreamAux5To9DI t nd p k 3 := by
    funext ul uu s; unfold verifyUStreamD3 verifyUStreamAux5To9DI; rw [h2]
  have h4 : verifyUStreamD4 t nd p k = verifyUStreamAux5To9DI t nd p k 4 := by
    funext ul uu s; unfold verifyUStreamD4 verifyUStreamAux5To9DI; rw [h3]
  have h5 : verifyUStreamD5 t nd p k = verifyUStreamAux5To9DI t nd p k 5 := by
    funext ul uu s; unfold verifyUStreamD5 verifyUStreamAux5To9DI; rw [h4]
  have h6 : verifyUStreamD6 t nd p k = verifyUStreamAux5To9DI t nd p k 6 := by
    funext ul uu s; unfold verifyUStreamD6 verifyUStreamAux5To9DI; rw [h5]
  have h7 : verifyUStreamD7 t nd p k = verifyUStreamAux5To9DI t nd p k 7 := by
    funext ul uu s; unfold verifyUStreamD7 verifyUStreamAux5To9DI; rw [h6]
  have h8 : verifyUStreamD8 t nd p k = verifyUStreamAux5To9DI t nd p k 8 := by
    funext ul uu s; unfold verifyUStreamD8 verifyUStreamAux5To9DI; rw [h7]
  have h9 : verifyUStreamD9 t nd p k = verifyUStreamAux5To9DI t nd p k 9 := by
    funext ul uu s; unfold verifyUStreamD9 verifyUStreamAux5To9DI; rw [h8]
  have h10 : verifyUStreamD10 t nd p k = verifyUStreamAux5To9DI t nd p k 10 := by
    funext ul uu s; unfold verifyUStreamD10 verifyUStreamAux5To9DI; rw [h9]
  have h11 : verifyUStreamD11 t nd p k = verifyUStreamAux5To9DI t nd p k 11 := by
    funext ul uu s; unfold verifyUStreamD11 verifyUStreamAux5To9DI; rw [h10]
  funext ul uu s; unfold verifyUStreamD12 verifyUStreamAux5To9DI; rw [h11]

def verifyUStreamFast5To9DI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (pre : CellCountPrecompDI) (k uFuel : Nat) (ulI uuI : DInterval) (s : Nat) : Option Nat :=
  if Nat.beq uFuel 12 then verifyUStreamD12 tTree node512 pre k ulI uuI s
  else verifyUStreamAux5To9DI tTree node512 pre k uFuel ulI uuI s

theorem verifyUStreamFast5To9DI_eq (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (pre : CellCountPrecompDI) (k uFuel : Nat) (ulI uuI : DInterval) (s : Nat) :
    verifyUStreamFast5To9DI tTree node512 pre k uFuel ulI uuI s =
      verifyUStreamAux5To9DI tTree node512 pre k uFuel ulI uuI s := by
  unfold verifyUStreamFast5To9DI
  cases h : Nat.beq uFuel 12 with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    have hu : uFuel = 12 := Nat.beq_eq.mp h
    subst hu
    rw [verifyUStreamD12_eq]

def verifyAllKUStreamLoopDI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (pre : CellCountPrecompDI) (uFuel : Nat) (negHalf zeroI posHalf : DInterval) :
    Nat → Nat → Nat → Option Nat
  | 0, _, cur => some cur
  | rem + 1, k, cur =>
    Option.bind (verifyUStreamFast5To9DI tTree node512 pre k uFuel negHalf zeroI cur) fun c1 =>
    forceHighNat c1 fun c1F =>
    Option.bind (verifyUStreamFast5To9DI tTree node512 pre k uFuel zeroI posHalf c1F) fun c2 =>
    forceHighNat c2 fun c2F =>
      verifyAllKUStreamLoopDI tTree node512 pre uFuel negHalf zeroI posHalf rem (Nat.add k 1) c2F

/-- Verifies outer rays + all `k = 0..n` on `[-1/2, 0]` and `[0, 1/2]` from `uStream`. -/
def verifyAllKUStream5To9DI (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (pre : CellCountPrecompDI) (uFuel s : Nat) : Bool :=
  pre.rayNegOk && pre.rayPosOk &&
  forceHighDI (DInterval.neg (DInterval.ofURat ⟨1, 2⟩)) fun negHalf =>
  forceHighDI (DInterval.ofURat ⟨1, 2⟩) fun posHalf =>
    match verifyAllKUStreamLoopDI tTree node512 pre uFuel negHalf DInterval.zero posHalf
        (Nat.add pre.n 1) 0 s with
    | some leftover => Nat.beq leftover 0
    | none => false

/-- 3D parameter box `[pl, pu] × [s0l, s0u] × [s1l, s1u]`. -/
structure CellBox5To9 where
  pl : URat
  pu : URat
  s0l : URat
  s0u : URat
  s1l : URat
  s1u : URat
deriving Repr, DecidableEq

/-- Recursive binary certificate tree over `[pl, pu] × [s0l, s0u] × [s1l, s1u]`. -/
inductive CellTree5To9 where
  | split (axis : Nat) (cut : URat) (left right : CellTree5To9)
  | pruneTangent (refines : List RefineStepSpec)
  | pruneOutward (refines : List RefineStepSpec)
  | pruneRectEmpty (refines : List RefineStepSpec) (rtree : Rect2DTree)
  | pruneFarkas (refines : List RefineStepSpec) (fkDual : URat × URat)
  | pruneRhoBounds (refines : List RefineStepSpec) (lpRlo lpRhi : URat × URat) (rlCertU : URat)
  | pruneVerts4D (refines : List RefineStepSpec) (lpRlo lpRhi : URat × URat) (rlCertU : URat)
  | pass (refines : List RefineStepSpec) (lpRlo lpRhi : URat × URat) (rlCertU : URat) (uStream : Nat)
deriving Repr, DecidableEq

/-- Parameterized cell-tree verifier matching `verify_cell_tree_di`. -/
def checkCellTree5To9Aux (tTree : TransBinTree TransNodeDI) (node512 : TransNodeDI)
    (n : Nat) (rminOptU : Option URat) (rcapU : URat) (uFuel : Nat)
    (box : CellBox5To9) (tree : CellTree5To9) : Bool :=
  match tree with
  | .split axis cutU left right =>
    cutU.valid &&
    if Nat.beq axis 0 then
      URat.leVal box.pl cutU && URat.leVal cutU box.pu &&
      checkCellTree5To9Aux tTree node512 n rminOptU rcapU uFuel { box with pu := cutU } left &&
      checkCellTree5To9Aux tTree node512 n rminOptU rcapU uFuel { box with pl := cutU } right
    else if Nat.beq axis 1 then
      URat.leVal box.s0l cutU && URat.leVal cutU box.s0u &&
      checkCellTree5To9Aux tTree node512 n rminOptU rcapU uFuel { box with s0u := cutU } left &&
      checkCellTree5To9Aux tTree node512 n rminOptU rcapU uFuel { box with s0l := cutU } right
    else if Nat.beq axis 2 then
      URat.leVal box.s1l cutU && URat.leVal cutU box.s1u &&
      checkCellTree5To9Aux tTree node512 n rminOptU rcapU uFuel { box with s1u := cutU } left &&
      checkCellTree5To9Aux tTree node512 n rminOptU rcapU uFuel { box with s1l := cutU } right
    else false
  | .pruneTangent refines =>
    match verifyRefineSteps5To9DI n box.pl box.pu box.s0l box.s0u box.s1l box.s1u rcapU refines with
    | none => false
    | some st =>
      match coupledTangentRhoExcessLo5To9DI st.plI st.puI st.vI st.qlI st.quI
          st.s0lI st.s0uI st.s1lI st.s1uI (DInterval.ofURat st.a0MaxU) (DInterval.ofURat st.a1MaxU) st.rcapI with
      | none => false
      | some ex => SInt.blt SInt.zero ex
  | .pruneOutward refines =>
    match verifyRefineSteps5To9DI n box.pl box.pu box.s0l box.s0u box.s1l box.s1u rcapU refines with
    | none => false
    | some st =>
      let rI := DInterval.ofURat st.rUrat
      let o0uHi := (DInterval.sub (DInterval.mul st.huPt rI) st.plI).hi
      let o1uHi := (DInterval.sub (DInterval.mul st.huPt rI) st.qlI).hi
      SInt.blt o0uHi SInt.zero || SInt.blt o1uHi SInt.zero ||
      SInt.blt (DInterval.mul (ptDI o0uHi) (DInterval.ofURat st.a0MaxU)).hi st.s0lI.lo ||
      SInt.blt (DInterval.mul (ptDI o1uHi) (DInterval.ofURat st.a1MaxU)).hi st.s1lI.lo
  | .pruneRectEmpty refines rtree =>
    match verifyRefineSteps5To9DI n box.pl box.pu box.s0l box.s0u box.s1l box.s1u rcapU refines with
    | none => false
    | some st =>
      let rI := DInterval.ofURat st.rUrat
      let o0uHi := (DInterval.sub (DInterval.mul st.huPt rI) st.plI).hi
      let o1uHi := (DInterval.sub (DInterval.mul st.huPt rI) st.qlI).hi
      checkRect2dTree5To9DI rtree st.plI st.puI st.vI st.qlI st.quI
        st.s0lI st.s0uI st.s1lI st.s1uI o0uHi o1uHi st.rcapI st.hasDcap st.dcapHi
        st.a0MinU st.a0MaxU st.a1MinU st.a1MaxU ⟨1, 1⟩ ⟨0, 1⟩ ⟨1, 1⟩ ⟨0, 1⟩ ⟨0, 1⟩
  | .pruneFarkas refines fkDual =>
    match verifyRefineSteps5To9DI n box.pl box.pu box.s0l box.s0u box.s1l box.s1u rcapU refines with
    | none => false
    | some st =>
      match computeMuBoxAndHalfplanes5To9DI st.plI st.puI st.vI st.qlI st.quI
          st.s0lI st.s0uI st.s1lI st.s1uI st.huPt
          st.rUrat st.a0MinU st.a0MaxU st.a1MinU st.a1MaxU
          st.rcapI st.hasDcap st.dcapHi with
      | none => false
      | some mh =>
        checkRect2dFarkas5To9DI mh.mu0I mh.mu1I mh.a1Hp mh.b1Hp mh.rhsRhoHi
          st.hasDcap mh.a2Hp mh.b2Hp mh.rhsDefHi fkDual.1 fkDual.2
  | .pruneRhoBounds refines lpRlo lpRhi rlCertU =>
    match verifyRefineSteps5To9DI n box.pl box.pu box.s0l box.s0u box.s1l box.s1u rcapU refines with
    | none => false
    | some st =>
      match computeMuBoxAndHalfplanes5To9DI st.plI st.puI st.vI st.qlI st.quI
          st.s0lI st.s0uI st.s1lI st.s1uI st.huPt
          st.rUrat st.a0MinU st.a0MaxU st.a1MinU st.a1MaxU
          st.rcapI st.hasDcap st.dcapHi with
      | none => false
      | some mh =>
        match evalRhoBoundsFromDual5To9DI st.plI st.puI st.vI st.qlI st.quI
            st.s0lI st.s0uI st.s1lI st.s1uI st.hlPt st.huPt st.rcapI
            st.hasDcap mh lpRlo lpRhi rlCertU with
        | none => false
        | some (rlLo, ruHi, _) =>
          let rcapPruned := SInt.blt st.rcapI.hi rlLo
          let rminPruned :=
            match rminOptU with
            | none => false
            | some rmU => rmU.valid && SInt.ble ruHi (DInterval.ofURat rmU).lo
          let cornerPruned :=
            Nat.beq n 5 &&
            match betaBounds5To9DI st.plI st.puI st.vI st.qlI st.quI
                st.s0lI st.s0uI st.s1lI st.s1uI with
            | none => false
            | some bI =>
              SInt.ble (DInterval.ofURat ⟨477, 400⟩).hi rlLo &&
              SInt.ble (DInterval.ofURat ⟨17, 50⟩).hi bI.lo
          rcapPruned || rminPruned || cornerPruned
  | .pruneVerts4D refines lpRlo lpRhi rlCertU =>
    match verifyRefineSteps5To9DI n box.pl box.pu box.s0l box.s0u box.s1l box.s1u rcapU refines with
    | none => false
    | some st =>
      match computeMuBoxAndHalfplanes5To9DI st.plI st.puI st.vI st.qlI st.quI
          st.s0lI st.s0uI st.s1lI st.s1uI st.huPt
          st.rUrat st.a0MinU st.a0MaxU st.a1MinU st.a1MaxU
          st.rcapI st.hasDcap st.dcapHi with
      | none => false
      | some mh =>
        match evalRhoBoundsFromDual5To9DI st.plI st.puI st.vI st.qlI st.quI
            st.s0lI st.s0uI st.s1lI st.s1uI st.hlPt st.huPt st.rcapI
            st.hasDcap mh lpRlo lpRhi rlCertU with
        | none => false
        | some (rlLo, _, _) =>
          match buildCellCountPrecomp5To9DI tTree node512 n
              box.pl box.pu box.s0l box.s0u box.s1l box.s1u
              st.a0MinU st.a0MaxU st.a1MinU st.a1MaxU
              rlLo st.rUrat st.rcapI st.hasDcap st.dcapHi with
          | none => false
          | some pre =>
            pre.force fun preF =>
              Grid16.all (fun hr => SInt.blt SInt.zero hr) preF.hRhoLo ||
              (st.hasDcap && Grid16.all (fun hd => SInt.blt SInt.zero hd) preF.hDefLo)
  | .pass refines lpRlo lpRhi rlCertU uStream =>
    match verifyRefineSteps5To9DI n box.pl box.pu box.s0l box.s0u box.s1l box.s1u rcapU refines with
    | none => false
    | some st =>
      match computeMuBoxAndHalfplanes5To9DI st.plI st.puI st.vI st.qlI st.quI
          st.s0lI st.s0uI st.s1lI st.s1uI st.huPt
          st.rUrat st.a0MinU st.a0MaxU st.a1MinU st.a1MaxU
          st.rcapI st.hasDcap st.dcapHi with
      | none => false
      | some mh =>
        match evalRhoBoundsFromDual5To9DI st.plI st.puI st.vI st.qlI st.quI
            st.s0lI st.s0uI st.s1lI st.s1uI st.hlPt st.huPt st.rcapI
            st.hasDcap mh lpRlo lpRhi rlCertU with
        | none => false
        | some (rlLo, _, _) =>
          match buildCellCountPrecomp5To9DI tTree node512 n
              box.pl box.pu box.s0l box.s0u box.s1l box.s1u
              st.a0MinU st.a0MaxU st.a1MinU st.a1MaxU
              rlLo st.rUrat st.rcapI st.hasDcap st.dcapHi with
          | none => false
          | some pre => pre.force fun preF => verifyAllKUStream5To9DI tTree node512 preF uFuel uStream

/-- Top-level kernel-executable `CellTree5To9` verifier instantiating `transNodesTree512`. -/
@[inline] def checkCellTree5To9 (n : Nat) (rminOptU : Option URat) (rcapU : URat) (uFuel : Nat)
    (box : CellBox5To9) (tree : CellTree5To9) : Bool :=
  checkCellTree5To9Aux transNodesTree512 transNode512 n rminOptU rcapU uFuel box tree

/-- Verifies that a list of pre-certified `CellBox5To9` panels contiguously covers
`[pStart, pEnd] × [0, 1/2] × [0, 1/2]`. -/
def checkPanelBoxesCover5To9 (pCur pEnd : URat) : List CellBox5To9 → Bool
  | [] => pCur.valid && pEnd.valid && URat.leVal pEnd pCur
  | b :: rest =>
    b.pl.valid && b.pu.valid && b.s0l.valid && b.s0u.valid && b.s1l.valid && b.s1u.valid &&
    pCur.valid &&
    URat.leVal b.pl pCur && URat.leVal b.pl b.pu &&
    URat.leVal b.s0l ⟨0, 1⟩ && URat.leVal ⟨1, 2⟩ b.s0u &&
    URat.leVal b.s1l ⟨0, 1⟩ && URat.leVal ⟨1, 2⟩ b.s1u &&
    checkPanelBoxesCover5To9 b.pu pEnd rest

/-- Composes pre-verified left and right `CellTree5To9` children across a `.split` spine node
without re-evaluating the subtrees in the kernel. -/
theorem checkCellTree5To9_split_of_children
    {n : Nat} {rminOptU : Option URat} {rcapU : URat} {uFuel : Nat}
    {box boxL boxR : CellBox5To9} {axis : Nat} {cutU : URat} {left right : CellTree5To9}
    (hcut_v : cutU.valid = true)
    (hord :
      if Nat.beq axis 0 then
        URat.leVal box.pl cutU = true ∧ URat.leVal cutU box.pu = true ∧
          boxL = { box with pu := cutU } ∧ boxR = { box with pl := cutU }
      else if Nat.beq axis 1 then
        URat.leVal box.s0l cutU = true ∧ URat.leVal cutU box.s0u = true ∧
          boxL = { box with s0u := cutU } ∧ boxR = { box with s0l := cutU }
      else
        Nat.beq axis 2 = true ∧
          URat.leVal box.s1l cutU = true ∧ URat.leVal cutU box.s1u = true ∧
          boxL = { box with s1u := cutU } ∧ boxR = { box with s1l := cutU })
    (hL : checkCellTree5To9 n rminOptU rcapU uFuel boxL left = true)
    (hR : checkCellTree5To9 n rminOptU rcapU uFuel boxR right = true) :
    checkCellTree5To9 n rminOptU rcapU uFuel box (.split axis cutU left right) = true := by
  unfold checkCellTree5To9 checkCellTree5To9Aux
  rw [hcut_v, Bool.true_and]
  by_cases ha0 : Nat.beq axis 0 = true
  · simp only [ha0, ↓reduceIte] at hord ⊢
    rcases hord with ⟨h1, h2, rfl, rfl⟩
    unfold checkCellTree5To9 at hL hR
    simp [h1, h2, hL, hR]
  · have ha0_f := Bool.eq_false_iff.mpr ha0
    simp only [ha0_f, Bool.false_eq_true, ↓reduceIte] at hord ⊢
    by_cases ha1 : Nat.beq axis 1 = true
    · simp only [ha1, ↓reduceIte] at hord ⊢
      rcases hord with ⟨h1, h2, rfl, rfl⟩
      unfold checkCellTree5To9 at hL hR
      simp [h1, h2, hL, hR]
    · have ha1_f := Bool.eq_false_iff.mpr ha1
      simp only [ha1_f, Bool.false_eq_true, ↓reduceIte] at hord ⊢
      rcases hord with ⟨ha2, h1, h2, rfl, rfl⟩
      unfold checkCellTree5To9 at hL hR
      simp [ha2, h1, h2, hL, hR]

end BerryEsseen
