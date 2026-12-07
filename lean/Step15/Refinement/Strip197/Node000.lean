module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip197.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨37/70, 223/420⟩
  | .rho => ⟨2109985188621/1400000000000, 12707135422307/8400000000000⟩
  | .gamma => ⟨435863904801/350000000000, 219297816669/175000000000⟩
  | .fourth => ⟨9007/3531, 325587/126671⟩
def t : StripProblem Step15.step.index := ⟨⟨197/840, 33/140⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨384937401/3200000000, 2291734923/4000000000⟩, ⟨2066103587/4375000000, 158299388603/140000000000⟩⟩, ⟨426064089187626089/1507532800000000000, 1985476879/4000000000⟩, 753547201837093925151486675764410513797561594353/128171602956019879138698156456192000000000000000, ⟨-41723546308013361117474144881714878477849/13913679720402977686993612800000000000000, 272529247136386728852164426248291530406519/149547282395274599038248528000000000000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160⟩, 11166863478833189078398069827601639871/20061863275501977600000000000000000000, ⟨6816979/2000000, 996391/500000, -8078951/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨256283/100000, 104419/25000⟩
def last : NineSteps := ⟨[⟨29289068725/75772266912, 68784361393/79419075160, 4935201/25000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 336437/2000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 16654913/100000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 2080697/12500000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 8322527/50000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 665801/4000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 520157/3125000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 520157/3125000⟩], ⟨29289068725/75772266912, 68784361393/79419075160, 520157/3125000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip197.Node000
