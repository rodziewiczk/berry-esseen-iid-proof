module
public import integration.CompactConservation
public import Step15.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step15.Refinement.Strip218.Node004
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨67/140, 101/210⟩
  | .rho => ⟨1959621378837/1400000000000, 5898537975091/4200000000000⟩
  | .gamma => ⟨3052222762811/2800000000000, 2303972126717/2100000000000⟩
  | .fourth => ⟨33067/15111, 74703/33899⟩
def t : StripProblem Step15.step.index := ⟨⟨109/420, 73/280⟩, ⟨⟨⟨15361/12000, 153137/96000⟩, ⟨1876460229/8000000000, 16506993267/32000000000⟩, ⟨44538094987/84000000000, 211785490873/210000000000⟩⟩, ⟨20367434281817961909843/61254800000000000000000, 2430255601/5000000000⟩, 242634545352743160802366929882706444559613117/59847517169244180188502000993920000000000000, ⟨-21943061555890515674501155518764436154719/9656436672272864378842075600000000000000, 102180023355926321034974679344863432710131/213283731112767730946472919950000000000000⟩, ⟨59986343937/140235420304, 178735165447/155294859152⟩, 1678881112672377296161726458183968845005116911/3937412955115100000000000000000000000000000000, ⟨10275613/5000000, -755087/2000000, 31253969/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨204493/100000, 352637/100000⟩
def last : NineSteps := ⟨[⟨59986343937/140235420304, 178735165447/155294859152, 4381103/50000000⟩, ⟨59986343937/140235420304, 63366603/50000000, 1939011/25000000⟩, ⟨59986343937/140235420304, 65066881/50000000, 7584449/100000000⟩, ⟨59986343937/140235420304, 130934301/100000000, 3769627/50000000⟩, ⟨59986343937/140235420304, 131124027/100000000, 7528641/100000000⟩, ⟨59986343937/140235420304, 26233737/20000000, 1505227/20000000⟩, ⟨59986343937/140235420304, 131179193/100000000, 3762773/50000000⟩, ⟨59986343937/140235420304, 26236333/20000000, 7525407/100000000⟩], ⟨59986343937/140235420304, 26236333/20000000, 7525407/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step15.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step15.Refinement.Strip218.Node004
