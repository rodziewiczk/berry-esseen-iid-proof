module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip199.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨11/21, 221/420⟩
  | .rho => ⟨314167550819/210000000000, 1576637683577/1050000000000⟩
  | .gamma => ⟨10761077141/8750000000, 10395514833449/8400000000000⟩
  | .fourth => ⟨201/80, 322923/127559⟩
def t : StripProblem Step15.step.index := ⟨⟨199/840, 5/21⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨384937401/3200000000, 2291734923/4000000000⟩, ⟨2066103587/4375000000, 22352466893/20000000000⟩⟩, ⟨426064089187626089/1507532800000000000, 1985476879/4000000000⟩, 2252482923851596102208402182866648929133727689223/385365715548954482338017263734553600000000000000, ⟨-41723546308013361117474144881714878477849/13913679720402977686993612800000000000000, 272529247136386728852164426248291530406519/149547282395274599038248528000000000000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160⟩, 101757413276048103305582628448414758839/181812411446067200000000000000000000000, ⟨6816979/2000000, 996391/500000, -8078951/10000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨256283/100000, 104419/25000⟩
def last : NineSteps := ⟨[⟨29289068725/75772266912, 68784361393/79419075160, 2483757/12500000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 16913693/100000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 16743771/100000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 8367111/50000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 8366843/50000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 2091707/12500000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 8366827/50000000⟩, ⟨29289068725/75772266912, 68784361393/79419075160, 8366827/50000000⟩], ⟨29289068725/75772266912, 68784361393/79419075160, 8366827/50000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip199.Node000
