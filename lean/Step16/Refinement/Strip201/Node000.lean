module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip201.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨109/210, 73/140⟩
  | .rho => ⟨3118779160727/2100000000000, 2086784751277/1400000000000⟩
  | .gamma => ⟨1700311533987/1400000000000, 3422028987617/2800000000000⟩
  | .fourth => ⟨79743/32219, 35587/14271⟩
def t : StripProblem Step16.step.index := ⟨⟨67/280, 101/420⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨128312467/800000000, 2291734923/4000000000⟩, ⟨19227928753/35000000000, 158299388603/140000000000⟩⟩, ⟨426064089187626089/1507532800000000000, 9870536261/20000000000⟩, 104836117824481165886315545067077651567055378519/17968033767732966882691249737984000000000000000, ⟨-41723546308013361117474144881714878477849/13913679720402977686993612800000000000000, 1792545656477088697255936648588699132771/1101395234725813833405831000000000000000⟩, ⟨602291074/1428721809, 18813036149/19741072522⟩, 103001691966882125705582628448414758839/183056690136901222400000000000000000000, ⟨15403987/5000000, 19605333/10000000, -16265061/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨250261/100000, 412859/100000⟩
def last : NineSteps := ⟨[⟨602291074/1428721809, 18813036149/19741072522, 2058181/12500000⟩, ⟨602291074/1428721809, 18813036149/19741072522, 1737259/12500000⟩, ⟨602291074/1428721809, 98656011/100000000, 3445999/25000000⟩, ⟨602291074/1428721809, 20077501/20000000, 13689517/100000000⟩, ⟨602291074/1428721809, 12662239/12500000, 6820073/50000000⟩, ⟨602291074/1428721809, 10176821/10000000, 3403611/25000000⟩, ⟨602291074/1428721809, 10200931/10000000, 13601223/100000000⟩, ⟨602291074/1428721809, 5106621/5000000, 679723/5000000⟩], ⟨602291074/1428721809, 5106621/5000000, 679723/5000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip201.Node000
