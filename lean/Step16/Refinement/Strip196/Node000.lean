module
public import integration.CompactConservation
public import Step16.Setup
public import integration.StripReplay
@[expose] public section
open Sharp Sharp.ClusterSide Sharp.Fifteen BerryEsseen MeasureTheory
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Sharp.Step16.Refinement.Strip196.Node000
def bernoulli : MomentKind → RationalRange
  | .beta => ⟨223/420, 8/15⟩
  | .rho => ⟨12707135421467/8400000000000, 7592130247/5000000000⟩
  | .gamma => ⟨438595633303/350000000000, 378292995011/300000000000⟩
  | .fourth => ⟨325587/126671, 417/161⟩
def t : StripProblem Step16.step.index := ⟨⟨7/30, 197/840⟩, ⟨⟨⟨12961/9600, 7361/4000⟩, ⟨128312467/800000000, 9477695007/16000000000⟩, ⟨130489451039/210000000000, 161556372529/140000000000⟩⟩, ⟨426064089187626089/1507532800000000000, 9870536261/20000000000⟩, 104836117824481165886315545067077651567055378519/17968033767732966882691249737984000000000000000, ⟨-41723546308013361117474144881714878477849/13913679720402977686993612800000000000000, 1792545656477088697255936648588699132771/1101395234725813833405831000000000000000⟩, ⟨9124353087/22220546128, 18813036149/19741072522⟩, 99869689097830733705582628448414758839/179924687267849830400000000000000000000, ⟨31369711/10000000, 19605333/10000000, -16265061/20000000⟩⟩, bernoulli⟩
theorem binary_valid (k : MomentKind) : k.valid t.p (t.base k) := by cases k <;> decide +kernel
def state0 := t.start
def rays : RefinementRadii := ⟨250261/100000, 415267/100000⟩
def last : NineSteps := ⟨[⟨9124353087/22220546128, 18813036149/19741072522, 2091681/12500000⟩, ⟨9124353087/22220546128, 6050949/6250000, 14170831/100000000⟩, ⟨9124353087/22220546128, 101093249/100000000, 875671/6250000⟩, ⟨9124353087/22220546128, 51651917/50000000, 694329/5000000⟩, ⟨9124353087/22220546128, 20890761/20000000, 3455523/25000000⟩, ⟨9124353087/22220546128, 13129933/12500000, 13788947/100000000⟩, ⟨9124353087/22220546128, 105334951/100000000, 13772157/100000000⟩, ⟨9124353087/22220546128, 2637083/2500000, 13763709/100000000⟩], ⟨9124353087/22220546128, 2637083/2500000, 13763709/100000000⟩⟩
theorem rays_ok : t.checkRadii state0 rays := by decide +kernel
theorem last_ok : last.check (t.data state0 rays) (t.firstGeometry state0 rays) := NineSteps.check_of_untilFixed (by decide +kernel)
theorem high : (169/125:ℚ) ≤ ((t.data state0 rays).encloseMoments last.penultimate t.base t.seed state0.moments.rho.hi (FixedIndex.absCeiling state0.moments.beta)).moments.rho.lo := by decide +kernel
theorem terminal {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P}
    (h : t.At H g) (s0 : t.start.Contains g H) : False := by
  exact h.momentExit_at s0 (Jump.small (idx:=Step16.step) h.first h.failure) rays_ok last_ok high
theorem excluded : Excludes t :=
  excludes_of_terminal (by decide +kernel) (by decide +kernel) binary_valid
    (fun h s => terminal h s)
end Sharp.Step16.Refinement.Strip196.Node000
